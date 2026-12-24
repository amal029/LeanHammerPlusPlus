# Reproducing the LeanHammer comparison

[Main results](../README.md#comparison-with-stock-leanhammer) · [Frozen inputs](cases.json) · [Original measurements](reference/trials.csv) · [Generated lemmas](reference/helpers.csv)

The eight examples test the released tactic on small, inspectable programs and propositions. The separate ninth problem exercises auxiliary-function synthesis. The comparison uses the prover code from [LeanHammer++ v0.1.0](https://github.com/amal029/LeanHammerPlusPlus/tree/35e67caf5e303829e4c0edad49f6f4d2852f20d3). The example files and this runner were added afterwards. Use a checkout containing this directory.

## Quick start

From the repository root with Lean 4.36.0 installed, run the two standalone examples. The runner needs Python 3.10 or later and uses only the standard library. No network or external solver is needed for these two goals.

```sh
lake build
python3 benchmarks/run.py --arms B --goals G7 G5 --output .lake/quick
cat .lake/quick/trials.csv
cat .lake/quick/helpers.csv
```

Every run includes offline checking. To check the saved proof terms again without invoking proof search, use

```sh
python3 benchmarks/run.py --replay .lake/quick
```

Use a new output directory for each run. The runner refuses to overwrite an earlier experiment. Keep the whole output directory together. Only replay local artifacts you trust, since Lean module files are binary inputs.

## Full comparison

The following commands run all 27 trials on one machine. The reference machine was an Apple M3 Max with 36 GB of memory. Allow several GB of free disk space for building the packages and retaining the traces. Use Git, curl and tar. Initial setup requires internet access. On Apple Silicon, upstream Zipperposition may require Rosetta. The runner also recognizes Linux builds of the upstream selector, which require Vulkan support.

```sh
lake build
git clone --depth 1 --branch v4.36.0 https://github.com/JOSHCLUNE/LeanHammer.git .lake/bench-Hammer
(cd .lake/bench-Hammer && lake build Hammer)
python3 benchmarks/run.py --arms A B C --goals G1 G2 G3 G4 G5 G6 G7 G8 P313 \
  --jobs 4 --output .lake/comparison
```

The runner verifies the [upstream commit](https://github.com/JOSHCLUNE/LeanHammer/tree/93ab54b694b29352ac4a5862cd218a314c4501bd). To reuse a clean build of that checkout, pass `--hammer-dir /path/to/LeanHammer`. Its locked Lake dependencies include the cvc5 library and executable. To use the runner's default choice of cvc5, leave `HAMMERPP_CVC5` unset.

[Selector setup](selector.py) downloads the upstream server, weights and Lean declaration index, verifies their SHA-256 digests, and caches them under `.lake/selector`. The local server needs port `127.0.0.1:8766` free. The runner warms it up on [unrelated propositions](Ping.lean), uses it for A and C, then shuts it down before replay. The original run started from a previously populated local cache. The public runner starts each experiment with a fresh copy of `lean.db`. Premise rankings and timings can change with the index, concurrent load and platform.

### Offline replay and comparison

```sh
python3 benchmarks/run.py --replay .lake/comparison
(cd .lake/comparison && shasum -a 256 -c ../../benchmarks/reference/sources.sha256)
python3 - <<'PY'
import csv
from pathlib import Path

def read(path):
    with Path(path).open() as f:
        return {(r["goal"], r["arm"]): r for r in csv.DictReader(f)}

reference = read("benchmarks/reference/trials.csv")
current = read(".lake/comparison/trials.csv")
assert reference.keys() == current.keys()
for key, old in reference.items():
    new = current[key]
    print(*key, old["status"], "→", new["status"], new["seconds"], "s")
PY
```

On systems with GNU coreutils, `sha256sum -c` also works. These hashes cover the generated Lean trial files, including each tactic call and its options. The runner separately checks each input hash against the concatenation of its [definition file](../Examples/Inputs), one newline, and the goal in [cases.json](cases.json). Proof terms and elapsed times can vary across runs.

## What each configuration receives

Each trial starts in its own Lean process with the same definition module and statement for that goal. No induction variable, auxiliary lemma or proof of an earlier problem is supplied. G3 includes associativity and commutativity as hypotheses of the theorem.

| ID | Configuration | Tactic and options |
| --- | --- | --- |
| A | Stock LeanHammer | Imports `Hammer` and calls `hammer {wallclockTimeout := 120, solverLongTimeout := 24}` with local premise selection. |
| B | Standalone LeanHammer++ | Imports `LeanHammerPlusPlus` and calls `hammer++` with `hammerPlusPlus.stock false`. |
| C | Cooperative LeanHammer++ | Imports both packages. `hammer++` enables `hammerPlusPlus.stock` and `hammerPlusPlus.externalPremises`. The planner and stock branches share one deadline. |

* The trial order is shuffled with seed 729, with up to four workers and eight Lean threads per worker. P313 starts after every G1–G8 trial finishes. One attempt per pair. Each run saves the order in `manifest.json`.
* The theorem clock starts after import processing and ends before serialization. It includes premise selection, conjectures, helper proofs and target elaboration. `process_seconds` includes startup and output. The 120-second watchdog interrupts unfinished searches. It allows a short polling margin, but a proof reported after 120 seconds receives no credit. Separate guards bound startup and output.
* The recursion limit is 20,000 and the Lean heartbeat limit is disabled for the timed trials. B and C have a 120,000 ms internal deadline. Both may stop early. `premiseSelection.downloadCache false` disables automatic cache downloads during the trials. The local selector remains enabled in A and C.
* For P313, B and C can ask cvc5 1.3.2 for a proposal from a restricted grammar. A keeps its normal backends, including SMT. There was no separate test of whether synthesis was necessary.

## Reading the evidence

[Replay.lean](Replay.lean) gives each archive the same fresh base of Lean and the input definitions. It replays declarations through Lean's kernel and rejects incomplete terms, new axioms and unexpected axiom dependencies. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The runner checks the inventory and every replay result before counting a proof. No solver or tactic package is imported into this replay environment.

| Artifact in the output directory | Contents |
| --- | --- |
| `trials.csv`, `helpers.csv`, `summary.json` | Per-trial results, statements of generated helpers, dependencies, branch choices and diagnostic counts. |
| `runs/B/G7/Trial.lean`, `lean.log`, `search.json` | The complete generated source, captured Lean output, tactic settings, return code, clock and hashes for one example. Replace `B/G7` with any pair. |
| `graph.jsonl`, `events.jsonl`, `branches.jsonl`, `exchange.jsonl` | Planner decisions and solver proposals where those events occurred. `retrieval-*.json` records local premise queries and responses, when available. |
| `Trial.olean`, `helpers/`, `certificates/` | Target proof, generated helper bundles and intermediate proof graph certificates, where produced. |
| `offline.jsonl`, `offline.json` | Kernel receipts with the proof terms for targets and helpers, followed by a compact summary in a separate file. |

In [the original run](reference/trials.csv), Lean replayed 18 completed target proofs, 147 helper bundles and 3,209 graph certificates. These counts include repeated statements and partial work from unsuccessful searches. Only a checked target within the deadline counts as a success.

The `role` column of [helpers.csv](reference/helpers.csv) distinguishes direct calls from transitive dependencies, unused helpers and helpers from a run with no target proof. For example, standalone G7 generated ten declarations. Three were called directly, six occurred in the dependency closure, and two of those six prove the same associativity statement. Standalone G5 used three of four helpers. [The regression tests](../Tests/Showcase.lean) inspect the proof terms by type, independent of generated names.

**What stayed open.** On G6 the planner attempted `∀ t v, sumAcc v t = parallelSum t + v` three times in each of B and C. That generalization would suffice at zero. Neither branch finished its proof. Each planner log recorded two simplifier step-limit exceptions and 84 constant-name panic messages. The traces do not isolate a single cause. Stock LeanHammer returned premises for all nine inputs. The watchdog interrupted its unsuccessful calls before Lean flushed the complete tactic traces, so a timeout gives no diagnosis of the internal search.

## Reproduction check

The [second set of measurements](reproduction/trials.csv) came from a clean source checkout on the same Mac using the public runner, a fresh Lean premise index and the pinned local build of LeanHammer. All 27 trial files matched the reference hashes. Every per-goal result and winning branch matched. We kept the two runs separate.

| Offline check | [Original](reference/trials.csv) | [Reproduction](reproduction/trials.csv) |
| --- | ---: | ---: |
| Completed targets | 18/18 | 18/18 |
| Helper bundles | 147/147 | 145/145 |
| Intermediate certificates | 3,209/3,209 | 3,199/3,199 |

The two fewer helpers came from the unfinished cooperative search on G6. The [reproduced helpers](reproduction/helpers.csv) match every direct and indirect statement in the successful proofs. Intermediate certificate counts changed on G6 and G8. The search can do a different amount of work before a timeout or cancellation.

## Reading problem 3.13

The [Lean transcription](../Examples/Inputs/P313.lean) uses numbered operations from the [CCLemma fusion benchmark](https://github.com/cole-k/cc-lemma/blob/0ba31e36c69cbdad303852ddcb6cf18158f8f156/benchmarks/cclemma/optimization/fusion-algprog-ex3.13.ceg). The names in the main README are explanatory aliases only.

| Lean | Meaning |
| --- | --- |
| `D2`, `D3`, `D4`, `D5` | Unary numbers, lists of values, lists with indices, pairs of numbers |
| `f0`, `f6` | Addition and multiplication |
| `f1`, `f3`, `f7` | `shift` increments indices, `index` numbers values from zero, `weighted` sums index times value |
| `f11`, `f12`, `f13` | First projection, second projection and the recursive pair computation `fold` |
| `f10`, `f16` | The reference program and the first projection of the optimized computation |

The synthesized fold is equivalent to the following two equations. The second ignores the index `i`.

```text
sum (D4.c7 u)          = D2.c3
sum (D4.c8 i v rest)   = f0 v (sum rest)
```

The proof uses those two equations, five arithmetic laws, two shift lemmas and the joint invariant. To run just this proof with a local cvc5 1.3.2 executable, use

```sh
export HAMMERPP_CVC5=/absolute/path/to/cvc5
lake build Examples.Optional.IndexedSum Tests.Showcase
lake env lean Tests/Optional/IndexedSum.lean
lake env leanchecker -v Examples.Optional.IndexedSum
```

[The optional test](../Tests/Optional/IndexedSum.lean) locates the actual synthesized definition in the finished proof and checks both equations, both shift lemmas and the joint invariant. The test also audits the target's axioms. All expectations are elaborated after the proof.
