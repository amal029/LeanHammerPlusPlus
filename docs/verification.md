# Verification

[Home](../README.md) · [User guide](guide.md) · [Architecture](architecture.md)

## Standalone checks

With the version from [lean-toolchain](../lean-toolchain) already installed, run `./test.sh` from a clone of the repository. The default package declares no external Lake dependencies. The same script runs in [CI](../.github/workflows/ci.yml) on Linux and macOS after toolchain setup.

| Command | What it checks |
| --- | --- |
| `lake build` | Compile the public library and its imports. |
| `lake test` | Build [Tests.lean](../Tests.lean), including the standalone examples and regression modules, and audit the imported project theorems. |
| `lake env lean -j1 Tests/Session.lean` | Exercise the planner with quick tactics disabled and one elaboration worker. |
| `lake env leanchecker --fresh -v Tests` | Reconstruct the imported environment from an empty Lean kernel environment and replay its declarations. |

The axiom audit rejects new axiom declarations in the project modules. For each theorem, it permits only `propext`, `Classical.choice`, and `Quot.sound` as transitive axioms. This catches dependencies on `sorryAx` even when a term typechecks. Your own project can have additional assumptions. Run `#print axioms myTheorem` to inspect a particular result.

## Regression coverage

- [Interface](../Tests/Interface.lean) checks focusing, preservation of sibling goals, failure recovery, false propositions, non-propositional goals, and an invalid time budget.
- [Session](../Tests/Session.lean) forces the planner to handle algebra, tree induction, witnesses, and implication.
- [Replay](../Tests/Replay.lean) compiles representative replacement scripts without importing the tactic.
- [Discovery](../Tests/Discovery.lean) inspects the actual proof of double reversal for the generated reverse-of-join lemma.
- [Showcase](../Tests/Showcase.lean) follows the proof terms of the mirrored tree and tail-recursive reversal examples, then checks the types of the eight generated lemmas described in the README.
- [Baselines](../Tests/Baselines.lean) checks three examples where individual default calls to `simp`, `grind` and `omega` leave work. These tests do not compare tuned tactics or benchmark performance.

## Reproducing the comparison

The [benchmark guide](../benchmarks/README.md) covers both the two-example standalone check and the full three-configuration experiment. The additional CI step runs the two-example check and replays the proof archives using [Replay.lean](../benchmarks/Replay.lean). This imports only Lean and the matching input definitions to check each archive. The full comparison requires external dependencies and runs separately.

## Optional checks

The files in [Tests/Optional](../Tests/Optional) are separate so the default checks run without any extra package. In a compatible project that already imports the required dependency, copy the corresponding file into a source directory and build it as a module. Use `lake env leanchecker -v ModuleName` to replay that module against its compiled imports.

| File | Additional requirement | Exercise |
| --- | --- | --- |
| [MathlibBasic.lean](../Tests/Optional/MathlibBasic.lean) | Mathlib | Group inverse and commutative monoid proofs |
| [WithHammer.lean](../Tests/Optional/WithHammer.lean) | LeanHammer and its native dependencies | Cooperative search and an explicit upstream tactic call |
| [IndexedSum.lean](../Tests/Optional/IndexedSum.lean) | [The compiled example](../Examples/Optional/IndexedSum.lean) and Tests.Showcase | Check the equations of the synthesized fold, the shift laws and the joint invariant in the proof of 3.13 |
| [Cvc5.lean](../Tests/Optional/Cvc5.lean) | `HAMMERPP_CVC5` pointing to a cvc5 binary | Abduction and synthesis candidate decoding |

For the cvc5 smoke test alone, run `HAMMERPP_CVC5=/absolute/path/to/cvc5 lake env lean Tests/Optional/Cvc5.lean` after `lake build`. This checks the two proposal interfaces. cvc5 output is never accepted as a Lean proof.
