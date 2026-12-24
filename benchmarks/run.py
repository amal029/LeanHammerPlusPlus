"""Run frozen Lean examples in fresh processes. See benchmarks/README.md."""

import argparse
import datetime
import hashlib
import json
import os
import random
import signal
import subprocess
import time
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
from pathlib import Path

import selector
from results import collect

here = Path(__file__).resolve().parent
repo = here.parent
cases = json.loads((here / "cases.json").read_text())
sources = {
    path: digest
    for digest, path in (
        line.split()
        for line in (here / "reference/sources.sha256").read_text().splitlines()
    )
}
budget = 120
stock_rev = "93ab54b694b29352ac4a5862cd218a314c4501bd"
sysroot = Path(
    subprocess.check_output(["lean", "--print-prefix"], cwd=repo, text=True).strip()
)
lean = sysroot / "bin/lean"


def archives(d):
    return sorted(
        p
        for directory in [d, d / "helpers", d / "certificates"]
        for p in directory.glob("*.olean")
    )


def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def save(f, data):
    tmp = f.with_suffix(".partial")
    tmp.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n")
    tmp.replace(f)


def make(c, arm):
    d = Path("runs") / arm / c["name"]
    d.mkdir(parents=True, exist_ok=True)
    for p in ["helpers", "certificates"]:
        (d / p).mkdir(exist_ok=True)
    stock = arm != "B"
    plan = arm != "A"
    imports = (
        (["Hammer"] if stock else [])
        + (["LeanHammerPlusPlus"] if plan else [])
        + [c["module"]]
    )
    opts = [
        "Elab.async false",
        "maxRecDepth 20000",
        "maxHeartbeats 0",
        "linter.unusedVariables false",
    ]
    if stock:
        opts += [
            "premiseSelection.downloadCache false",
            "trace.hammer.premises true",
            "trace.hammer.profiling true",
            "trace.hammer.debug true",
            "trace.auto.tptp.printQuery true",
            "trace.auto.tptp.result true",
        ]
    if plan:
        opts += [
            "hammerPlusPlus.timeoutMs 120000",
            "trace.hammerPlusPlus true",
            "hammerPlusPlus.stock " + ("true" if stock else "false"),
        ]
    if stock and plan:
        opts += ["hammerPlusPlus.externalPremises true"]
    tac = (
        "hammer {wallclockTimeout := 120, solverLongTimeout := 24}"
        if not plan
        else "hammer++"
    )
    body = (
        "".join("import " + n + "\n" for n in imports)
        + "\n"
        + "".join("set_option " + o + "\n" for o in opts)
    )
    body += "\nnamespace Trial\n"
    if c["name"] not in ["G1", "G3"]:
        body += "open " + c["namespace"] + "\n"
    body += (
        """
run_cmd do
  let some d ← IO.getEnv "TRIAL_DIR" | throwError "missing trial directory"
  IO.FS.writeFile (System.FilePath.mk d / "start.ms") (toString (← IO.monoMsNow))

theorem result """
        + c["goal"]
        + " := by\n  "
        + tac
        + """

run_cmd do
  let some d ← IO.getEnv "TRIAL_DIR" | throwError "missing trial directory"
  IO.FS.writeFile (System.FilePath.mk d / "end.ms") (toString (← IO.monoMsNow))

end Trial
"""
    )
    f = d / "Trial.lean"
    f.write_text(body)
    if sha(f) != sources[str(f)]:
        raise ValueError(f"Trial source differs from the frozen comparison in {d}")
    return d, imports


def environment(d, arm, c):
    env = {
        k: v
        for k, v in os.environ.items()
        if not k.startswith(("LH_", "HAMMERPP_", "TRIAL_"))
    }
    paths = env["LEAN_PATH"].split(":")
    if arm == "B":
        env["LEAN_PATH"] = ":".join([paths[0], paths[1], paths[-1]])
    if arm == "A":
        env["LEAN_PATH"] = ":".join([paths[0], *paths[2:]])
    env["TRIAL_DIR"] = str(d.resolve())
    env["PATH"] = str(here / "tools") + ":" + env["PATH"]
    if arm != "A":
        for key in [
            "graph",
            "branches",
            "events",
            "exchange",
            "nested",
            "publications",
        ]:
            env["HAMMERPP_" + key.upper()] = str(d / (key + ".jsonl"))
        env["HAMMERPP_HELPERS"] = str(d / "helpers")
        env["HAMMERPP_GRAPH_PROOFS"] = str(d / "certificates")
        if c["name"] == "P313":
            env["HAMMERPP_CVC5"] = os.environ["CVC_BIN"]
    return env


def ms(f):
    try:
        return int(f.read_text().strip())
    except (FileNotFoundError, ValueError):
        return None


def run(pair):
    arm, c = pair
    d, imports = make(c, arm)
    if (d / "start.json").exists():
        raise RuntimeError(f"already attempted {d}")
    env = environment(d, arm, c)
    if arm != "B":
        selector.health()
    cmd = (
        [str(lean), "-j8"]
        + (["--load-dynlib=" + env["CVC_DYLIB"]] if arm != "B" else [])
        + ["--root", str(d), "-o", str(d / "Trial.olean"), str(d / "Trial.lean")]
    )
    row = dict(
        arm=arm,
        name=c["name"],
        goal_hash=c.get("sha256"),
        trial_hash=sha(d / "Trial.lean"),
        imports=imports,
        command=cmd,
        time_utc=now(),
        budget_s=budget,
        repeat=1,
        selector=arm != "B",
        cvc5_discovery="HAMMERPP_CVC5" in env,
    )
    save(d / "start.json", row)
    print(now(), arm, c["name"], "start", flush=True)
    stopped = ""
    with (d / "lean.log").open("wb") as log:
        start = time.monotonic()
        p = subprocess.Popen(
            cmd, env=env, stdout=log, stderr=subprocess.STDOUT, start_new_session=True
        )
        t0 = t1 = None
        try:
            while p.poll() is None:
                if t0 is None and ms(d / "start.ms") is not None:
                    t0 = time.monotonic()
                if t0 is not None and t1 is None and ms(d / "end.ms") is not None:
                    t1 = time.monotonic()
                cur = time.monotonic()
                if t0 is None and cur - start > 80:
                    stopped = "setup_error"
                if t0 is not None and t1 is None and cur - t0 > budget + 0.12:
                    stopped = "timeout"
                if t1 is not None and cur - t1 > 24:
                    stopped = "output_error"
                if stopped:
                    break
                time.sleep(0.025)
        finally:
            if p.poll() is None:
                try:
                    os.killpg(p.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            rc = p.wait()
        elapsed = time.monotonic() - start
    a, b = ms(d / "start.ms"), ms(d / "end.ms")
    charged = (
        (b - a) / 1000
        if a is not None and b is not None
        else budget if stopped == "timeout" else None
    )
    msg = (d / "lean.log").read_text(errors="replace")
    obj = d / "Trial.olean"
    if stopped:
        status = stopped
    elif charged is not None and charged > budget:
        status = "timeout"
    elif rc == 0 and obj.exists() and "error:" not in msg and charged is not None:
        status = "candidate"
    elif a is None:
        status = "setup_error"
    elif any(
        v in msg
        for v in [
            "hammer left",
            "unsolved goals",
            "failed to prove",
            "not solve",
            "time limit",
            "search exhausted",
            "left open",
            "no complete proof",
            "failed to close",
            "no tactic",
        ]
    ):
        status = "open"
    else:
        status = "inspect"
    row.update(
        status=status,
        elapsed_s=round(elapsed, 3),
        seconds=charged,
        returncode=rc,
        finish_utc=now(),
        proof_sha=sha(obj) if obj.exists() else None,
        helper_files=len(list((d / "helpers").glob("*.olean"))),
        graph_files=len(list((d / "certificates").glob("*.olean"))),
        errors=[s[:500] for s in msg.splitlines() if "error:" in s][:5],
    )
    row["archives"] = {str(f): sha(f) for f in archives(d)}
    save(d / "search.json", row)
    print(
        now(),
        arm,
        c["name"],
        status,
        charged,
        rc,
        row["helper_files"],
        row["graph_files"],
        str(row["errors"])[:130],
        flush=True,
    )
    return row


def verify(d):
    """Use just Lean and the input module, with a fresh kernel for each bundle."""
    s = json.loads((d / "search.json").read_text())
    if s["trial_hash"] != sources[str(d / "Trial.lean")]:
        raise ValueError(f"Unrecognized trial in {d}")
    paths = archives(d)
    expected = {str(p): sha(p) for p in paths}
    if expected != s["archives"] or sha(d / "Trial.lean") != s["trial_hash"]:
        raise RuntimeError(f"Evidence changed in {d}")
    data = []
    profile = ["Lean", s["imports"][-1]]
    start = time.monotonic()
    if paths:
        log = d / "offline.jsonl"
        cmd = [
            lean,
            "-j2",
            "--run",
            here / "Replay.lean",
            ",".join(profile),
            d,
            "target" if s["proof_sha"] else "only",
        ]
        with log.open("wb") as out:
            subprocess.run(cmd, stdout=out, stderr=subprocess.STDOUT, check=True)
        data = [
            json.loads(line)
            for line in log.read_text().splitlines()
            if line.startswith('{"')
        ]
    target = next((x for x in data if x["name"] == "Trial.result"), {})
    ok = (
        {x["path"] for x in data} == set(expected)
        and len(data) == len(expected)
        and all(x["verified"] for x in data)
    )
    verified = s["status"] == "candidate" and target.get("verified") is True and ok
    save(
        d / "offline.json",
        dict(
            verified=verified,
            ok=ok,
            profile=profile,
            expected=expected,
            seconds=round(time.monotonic() - start, 3),
            replays=[{k: v for k, v in a.items() if k != "proof"} for a in data],
        ),
    )
    if not ok or (s["status"] == "candidate" and not verified):
        raise RuntimeError(f"Kernel replay incomplete in {d}")
    print("Checked", d, len(paths), flush=True)


def replay():
    config = json.loads(Path("manifest.json").read_text())
    os.environ["LEAN_PATH"] = str(Path("bin").resolve())
    if {str(f): sha(f) for f in Path("bin/Inputs").glob("*.olean")} != config["inputs"]:
        raise RuntimeError("Input modules changed")
    subprocess.run([sysroot / "bin/leanchecker", "-v", "Inputs"], check=True)
    dirs = [Path("runs") / arm / name for arm, name in config["order"]]
    with ThreadPoolExecutor(2) as pool:
        list(pool.map(verify, dirs))
    rows = collect()
    if len(rows) != len(dirs) or any(
        x["stats"]["status"] not in ["verified", "open", "timeout"] for x in rows
    ):
        raise RuntimeError(
            "Incomplete run. Inspect trials.csv and the corresponding lean.log files."
        )


def setup(args, jobs):
    paths = [str(Path("bin").resolve()), str(repo / ".lake/build/lib/lean")]
    if not (Path(paths[1]) / "LeanHammerPlusPlus.olean").exists():
        raise RuntimeError("Run lake build in the repository first")
    cvc = args.hammer_dir / ".lake/packages/cvc5"
    if set(args.arms) != {"B"}:
        rev = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=args.hammer_dir, text=True
        ).strip()
        if rev != stock_rev or subprocess.check_output(
            ["git", "status", "--porcelain", "--untracked-files=no"],
            cwd=args.hammer_dir,
        ):
            raise RuntimeError("Expected a clean LeanHammer v4.36.0 checkout")
        paths.append(
            subprocess.check_output(
                ["lake", "env", "printenv", "LEAN_PATH"], cwd=args.hammer_dir, text=True
            ).strip()
        )
        [lib] = [
            p
            for p in (cvc / ".lake/build/lib").glob("libcvc5_cvc5.*")
            if p.suffix in (".so", ".dylib")
        ]
        os.environ["CVC_DYLIB"] = str(lib)
    else:
        paths.append(str(sysroot / "lib/lean"))
    if any(c["name"] == "P313" and arm != "A" for arm, c in jobs):
        binary = args.cvc5 or next(cvc.glob("cvc5-*/bin/cvc5"), None)
        if not binary:
            raise RuntimeError("Pass --cvc5 /path/to/cvc5 for P313")
        version = subprocess.check_output(
            [binary, "--version"], text=True
        ).splitlines()[0]
        if "version 1.3.2 " not in version + " ":
            raise RuntimeError(f"Expected cvc5 1.3.2, got {version}")
        os.environ["CVC_BIN"] = str(binary)
    os.environ.update(
        LEAN_PATH=os.pathsep.join(paths),
        LEAN_NUM_THREADS="8",
        OMP_NUM_THREADS="1",
        OPENBLAS_NUM_THREADS="1",
    )
    Path("bin/Inputs").mkdir(parents=True)
    for c in cases:
        if c["name"] not in args.goals:
            continue
        source = repo / "Examples/Inputs" / (c["name"] + ".lean")
        if (
            hashlib.sha256((source.read_text() + "\n" + c["goal"]).encode()).hexdigest()
            != c["sha256"]
        ):
            raise ValueError(f"Input changed for {source}")
        subprocess.run(
            [
                lean,
                "-j2",
                "--root",
                repo / "Examples",
                "-o",
                "bin/Inputs/" + c["name"] + ".olean",
                source,
            ],
            check=True,
        )
    save(
        Path("manifest.json"),
        dict(
            order=[(a, c["name"]) for a, c in jobs],
            workers=args.jobs,
            inputs={str(f): sha(f) for f in Path("bin/Inputs").glob("*.olean")},
            lean=subprocess.check_output([lean, "--version"], text=True).strip(),
            seed=729,
            budget_s=budget,
        ),
    )


def warmup():
    folder = Path("warmup")
    folder.mkdir()
    with (folder / "lean.log").open("wb") as log:
        subprocess.run(
            [
                lean,
                "-j8",
                "--load-dynlib=" + os.environ["CVC_DYLIB"],
                here / "Ping.lean",
            ],
            env=environment(folder, "C", {"name": "warmup"}),
            stdout=log,
            stderr=subprocess.STDOUT,
            check=True,
            timeout=600,
        )
    if not any(
        json.loads(f.read_text())
        for f in folder.glob("retrieval-*.output.json")
        if f.stat().st_size
    ):
        raise RuntimeError("No premises returned during warm-up. See warmup/lean.log")


def main():
    names = [c["name"] for c in cases]
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--arms", nargs="+", choices=list("ABC"), default=["B"])
    p.add_argument("--goals", nargs="+", choices=names, default=names[:-1])
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--hammer-dir", type=Path, default=repo / ".lake/bench-Hammer")
    p.add_argument("--cvc5", type=Path, default=os.getenv("HAMMERPP_CVC5"))
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--output", type=Path, default=repo / ".lake/comparison")
    mode.add_argument(
        "--replay",
        type=Path,
        help="check a completed local run without starting the solvers",
    )
    args = p.parse_args()
    if args.replay:
        os.chdir(args.replay)
        replay()
        return
    if (
        args.jobs < 1
        or len(set(args.arms)) != len(args.arms)
        or len(set(args.goals)) != len(args.goals)
    ):
        p.error("Choose a positive worker count and unique arms and goals")
    args.hammer_dir = args.hammer_dir.resolve()
    if args.cvc5:
        args.cvc5 = args.cvc5.resolve()
    args.output.mkdir(parents=True, exist_ok=False)
    os.chdir(args.output)
    jobs = [
        (a, c)
        for c in cases
        for a in "ABC"
        if a in args.arms and c["name"] in args.goals
    ]
    random.Random(729).shuffle(jobs)
    jobs.sort(key=lambda ac: ac[1]["name"] == "P313")
    setup(args, jobs)
    stock = any(a != "B" for a in args.arms)
    with selector.server(repo / ".lake/selector") if stock else nullcontext():
        if stock:
            warmup()
        for separate in (False, True):
            batch = [j for j in jobs if (j[1]["name"] == "P313") == separate]
            with ThreadPoolExecutor(args.jobs) as pool:
                list(pool.map(run, batch))
    replay()


if __name__ == "__main__":
    main()
