# Using LeanHammer++

[Home](../README.md) · [Examples](../Examples) · [Architecture](architecture.md) · [Verification](verification.md)

## Add the package

Use `leanprover/lean4:v4.36.0` in your project's `lean-toolchain`. The tactic uses Lean elaborator APIs, so the toolchain version matters. If you are starting from scratch, create a project with `lake +leanprover/lean4:v4.36.0 new TryHammer` and open the resulting project directory.

Choose the entry that matches your Lake file. In `lakefile.toml`, add

```toml
[[require]]
name = "LeanHammerPlusPlus"
git = "https://github.com/amal029/LeanHammerPlusPlus.git"
rev = "v0.1.0"
```

In a `lakefile.lean` that already imports Lake and opens `Lake DSL`, use

```lean
require LeanHammerPlusPlus from git
  "https://github.com/amal029/LeanHammerPlusPlus.git" @ "v0.1.0"
```

From the directory containing your Lake file, run

```sh
lake update LeanHammerPlusPlus
lake build LeanHammerPlusPlus
```

Save the following as `Try.lean`. Run `lake env lean Try.lean` or open the file in VS Code with the Lean extension.

```lean
import LeanHammerPlusPlus

theorem nextNumber (n : Nat) : ∃ m : Nat, m > n := by
  hammer++?

#print axioms nextNumber
```

The Infoview offers `exact ⟨n.succ, by omega⟩`. Click the suggestion and Lean rechecks the replacement. This example still compiles if you remove the import after accepting the suggestion. Larger proofs may refer to generated helpers. Keep `hammer++` if the tactic cannot print a replacement.

## Work one subgoal at a time

`hammer++` focuses on the current proposition. For example, you can solve one branch automatically and write the other by hand.

```lean
import LeanHammerPlusPlus

example (P Q : Prop) (p : P) (q : Q) : Q ∧ P := by
  hammer++_step
  · hammer++
  · exact p
```

Place the cursor after `hammer++_step`. Here Lean shows goals `Q` and `P`. Depending on the goal, the step tactic can introduce a binder, split an equivalence, simplify, or perform induction. If no structural step applies, it can fall back to the full search. See the [tree example](../Examples/Induction.lean) for a proof where you can inspect the induction hypotheses.

Use `first | hammer++ | your_tactic` to supply a fallback. On failure the initial proof state is restored. Use `constructor <;> hammer++` when you want to try every child of a conjunction.

## Tune an individual proof

```lean
import LeanHammerPlusPlus

set_option hammerPlusPlus.timeoutMs 30000 in
set_option hammerPlusPlus.quick false in
set_option trace.hammerPlusPlus true in
example (P Q : Prop) (p : P) (f : P → Q) : Q := by
  hammer++
```

| Option | Default | Effect |
| --- | --- | --- |
| `hammerPlusPlus.timeoutMs` | `10000` | Positive search budget in milliseconds. |
| `hammerPlusPlus.quick` | `true` | Try `assumption`, `rfl`, `simp`, `ac_rfl`, `simp_all` and `omega` before planning. |
| `trace.hammerPlusPlus` | `false` | Report the selected planner strategy on success. Quick proofs skip the planner. |
| `hammerPlusPlus.stock` | `true` | Allow an imported LeanHammer to cooperate. |
| `hammerPlusPlus.externalPremises` | `false` | Allow the imported LeanHammer to use its configured premise selector. |

Lean also enforces heartbeats and recursion limits. Increase `maxHeartbeats` locally if Lean reports that limit. Checking and printing a proof can add time after search. For a hard goal, try a structural step before increasing the budget.

## Optional integrations

**Mathlib.** If your project already uses a compatible Mathlib, import the modules you need and `LeanHammerPlusPlus`. The [group examples](../Tests/Optional/MathlibBasic.lean) use `Mathlib.Algebra.Group.Basic`.

**LeanHammer.** With a compatible installation of [LeanHammer](https://github.com/JOSHCLUNE/LeanHammer), import `Hammer` and `LeanHammerPlusPlus`. When the quick attempts leave a goal open, the two branches can compete within the same search budget. Use `set_option hammerPlusPlus.stock false` to run only the typed planner. Upstream premise selection may start a service or fetch model data if enabled. Check the upstream configuration before enabling it.

**cvc5.** Set `HAMMERPP_CVC5` to the absolute path of a trusted local executable in the environment launching Lean. Restart an existing Lean server to pick up changes. Eligible datatype searches can request an abduct or synthesized expression from a finite grammar. Lean still needs a proof of any proposed law. Leave the variable unset for standalone search.

## Troubleshooting

- **Unknown module**. Run the build in the directory containing the dependency declaration and restart the editor's Lean server.
- **Unknown tactic**. Add `import LeanHammerPlusPlus` at the top of the file. Keep the characters in `hammer++_step` together.
- **No solution**. Inspect the local hypotheses and try `hammer++_step`. A timeout or exhausted search says nothing about whether the statement is true.
- **No suggestion**. A proof can check even when its dependencies are difficult to print in the original context. Use `#print theoremName` to inspect it.
