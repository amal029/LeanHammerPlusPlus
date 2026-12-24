# Contributing to LeanHammer++

Small, self-contained Lean examples are particularly useful. For a bug report, include your imports, the complete proposition, the Lean version, any options you changed, and the exact diagnostic. Remove private hypotheses or paths before sharing traces.

## Local development

1. Install the toolchain specified by [lean-toolchain](lean-toolchain).
2. Run `lake build` and open the project root in your Lean editor.
3. Add a regression under [Tests](Tests) and import it in [Tests.lean](Tests.lean). Keep optional dependencies in [Tests/Optional](Tests/Optional).
4. Run `./test.sh`. For a faster iteration, use `lake test` before running the full kernel replay.

Keep the public import usable with Lean alone. A failed search must restore the caller's proof state. Evidence for a new search technique should include a small example that uses it and a regression that would catch its removal. For proof-generating changes, test the resulting proof term wherever practical.

Please keep pull requests focused. Explain the changed behavior, any search cost, and the tests you ran. Contributions are accepted under the [project license](LICENSE).
