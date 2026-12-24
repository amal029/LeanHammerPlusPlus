"""Read immutable trial artifacts. No proof search."""

import csv
import json
from pathlib import Path
from collections import Counter

cases = json.loads((Path(__file__).parent / "cases.json").read_text())
arms = ["A", "B", "C"]
meta = {c["name"]: c for c in cases}


def writecsv(path, rows):
    if not rows:
        return
    with open(path, "w", newline="") as h:
        w = csv.DictWriter(h, list(rows[0]))
        w.writeheader()
        w.writerows(rows)


def js(path):
    return json.loads(path.read_text())


def readlines(p):
    items = []
    if p.exists():
        for line in p.read_text(errors="replace").splitlines():
            try:
                items.append(json.loads(line))
            except json.JSONDecodeError:
                items.append({"event": "partial_record", "raw": line})
    return items


def analyze(d):
    s = js(d / "search.json")
    if not (d / "offline.json").exists():
        return None
    v = js(d / "offline.json")
    t = next((r for r in v["replays"] if r["name"] == "Trial.result"), {})

    logs = {
        n: readlines(d / (n + ".jsonl"))
        for n in ["events", "graph", "branches", "exchange", "publications", "nested"]
    }
    g, e = logs["graph"], logs["events"]
    graph_counts = Counter(r.get("event") for r in g)
    phases = Counter(r.get("phase", "") + "." + r.get("status", "") for r in e)
    types = {r["id"]: r["type"] for r in g if r.get("event") == "node"}
    names = {r["name"]: types.get(r["id"], "") for r in g if r.get("event") == "helper"}
    reached = t.get("reachable", [])
    direct = t.get("direct", [])
    checked = {r["name"]: r for r in v["replays"] if r["verified"]}
    rows = []
    for hf in sorted((d / "helpers").glob("*.olean")):
        n = hf.stem
        z = checked.get(n, {})
        rows.append(
            dict(
                arm=s["arm"],
                name=s["name"],
                symbol=n,
                checked=n in checked,
                role=(
                    "direct"
                    if n in direct
                    else "indirect" if n in reached else "unused" if t else "no target"
                ),
                statement=names.get(n) or z.get("type", ""),
                type_hash=z.get("typeHash"),
                proof_hash=z.get("proofHash"),
                dependencies=" ".join(z.get("direct", [])),
                axioms=" ".join(z.get("axioms", [])),
            )
        )
    msg = (d / "lean.log").read_text(errors="replace")
    winners = [q["branch"] for q in logs["branches"] if q.get("status") == "selected"]
    winner = (
        ("stock" if s["arm"] == "A" else winners[-1] if winners else "quick")
        if v["verified"]
        else ""
    )
    retrieval = []
    for f in sorted(d.glob("retrieval-*.input.json")):
        response = f.with_name(f.name.replace(".input.", ".output."))
        try:
            arr = js(response)
        except (OSError, ValueError):
            arr = []
        retrieval.append(
            dict(request=f.name, premises=len(arr), top=[v["name"] for v in arr[:5]])
        )
    clauses = [
        r["gap"]
        for r in e
        if r.get("phase") == "conjecture" and r.get("status") == "attempt"
    ]
    graph_proofs = [r for r in v["replays"] if "/certificates/" in r["path"]]
    rows_checked = [r for r in rows if r["checked"]]
    status = (
        "verified"
        if v["verified"]
        else "replay failed" if s["status"] == "candidate" else s["status"]
    )
    sum_attempts = sum(
        "sumAcc independent a = parallelSum a + independent" in p for p in clauses
    )
    if not set(reached) <= set(r["symbol"] for r in rows):
        raise RuntimeError(f"Missing helper declarations in {d}")
    attributes = dict(
        arm=s["arm"],
        goal=s["name"],
        title=meta[s["name"]]["title"],
        status=status,
        seconds=s["seconds"],
        process_seconds=s["elapsed_s"],
        winner=winner,
        checked_target=int(v["verified"]),
        helpers_generated=len(rows),
        helpers_verified=len(rows_checked),
        helpers_direct=len(direct),
        helpers_used=len(reached),
        used_statements=len(
            set(r["statement"] for r in rows if r["symbol"] in reached)
        ),
        graph_certificates=len(graph_proofs),
        graph_replayed=sum(r["verified"] for r in graph_proofs),
        all_archives_ok=v["ok"],
        axioms=" ".join(t.get("axioms", [])),
        replay_base=",".join(v["profile"]) if isinstance(v["profile"], list) else "-",
        graph_nodes=graph_counts["node"],
        plans=graph_counts["plan"],
        proved_nodes=graph_counts["proved"],
        candidates=graph_counts["candidate"],
        schedules=graph_counts["schedule"],
        conjecture_attempts=len(clauses),
        distinct_attempt_texts=len(set(clauses)),
        sum_invariant_attempts=sum_attempts,
        panic_count=msg.count("PANIC at "),
        simplify_exceptions=sum(
            "maximum number of steps" in q.get("detail", "") for q in e
        ),
        retrieval_requests=len(retrieval),
        retrieval_answers=sum(bool(q["premises"]) for q in retrieval),
        cooperation_rounds=sum(
            r.get("event") in ["plain", "supplied"] for r in logs["exchange"]
        ),
        supplied_helpers=sum(
            len(r.get("names", []))
            for r in logs["exchange"]
            if r.get("event") == "supplied"
        ),
        cvc5_proposals_on=s["cvc5_discovery"],
        abduction_calls=phases["solver.abduction.request"],
        abduction_answers=phases["solver.abduction.answer"],
        sygus_calls=phases["solver.sygus.request"],
        sygus_answers=phases["solver.sygus.answer"],
        exit_code=s["returncode"],
        elapsed_replay=v["seconds"],
        sha256=s["goal_hash"],
        proof_sha256=s["proof_sha"] or "",
        folder=str(d),
    )
    extra = dict(
        stats=attributes,
        proof=t,
        helper_rows=rows,
        branches=logs["branches"],
        retrieval=retrieval,
        graph_histogram=graph_counts,
        phase_histogram=phases,
        errors=s["errors"],
        warnings=[x for x in msg.splitlines() if "warning:" in x][:8],
        exchange=[(r.get("event"), r.get("elapsed_ms")) for r in logs["exchange"]],
    )
    (d / "summary.json").write_text(json.dumps(extra, ensure_ascii=False, indent=2))
    return extra


def collect():
    data = []
    for c in cases:
        for a in arms:
            d = Path("runs") / a / c["name"]
            if (d / "offline.json").exists():
                x = analyze(d)
                if x:
                    data.append(x)
    writecsv("trials.csv", [v["stats"] for v in data])
    writecsv("helpers.csv", [r for v in data for r in v["helper_rows"]])
    Path("summary.json").write_text(json.dumps(data, ensure_ascii=False, indent=2))
    for v in data:
        r = v["stats"]
        print(
            r["goal"],
            r["arm"],
            r["status"],
            r["seconds"],
            r["winner"],
            r["helpers_used"],
            r["used_statements"],
            r["retrieval_answers"],
            r["panic_count"],
        )
    return data
