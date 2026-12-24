# Changelog

## Unreleased

- Added examples of tree mirroring, tail-recursive reversal and indexed-sum fusion, with tests that inspect the lemmas used by the proofs.
- Added [reproducible comparisons](benchmarks/README.md) with stock LeanHammer, including the measured results, helper dependencies and offline proof replay.

## [0.1.0](https://github.com/amal029/LeanHammerPlusPlus/releases/tag/v0.1.0)

First standalone release of the Stage 9 planner for Lean 4.36.0.

- Solve a focused proposition with `hammer++`, request a checked suggestion with `hammer++?`, or work interactively with `hammer++_step`.
- Search over local algebraic laws, recursive datatypes, logic, and existential witnesses.
- Discover helper lemmas and track their dependencies in a proof graph.
- Optionally cooperate with an imported LeanHammer or request conjecture candidates from a local cvc5 executable.
- Run five example files, the interface regressions, a theorem dependency audit, and a fresh Lean kernel replay with `./test.sh`.

Search is bounded. A complete proof may use generated declarations that are difficult to turn into a short editor suggestion. Keep `hammer++` in those cases.
