![LeanHammer++ — Typed proof search for Lean 4](docs/assets/banner.svg)

<p align="center">
  <a href="https://github.com/amal029/LeanHammerPlusPlus/actions/workflows/ci.yml"><img alt="Lean CI" src="https://github.com/amal029/LeanHammerPlusPlus/actions/workflows/ci.yml/badge.svg"></a>
  <a href="lean-toolchain"><img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-245584"></a>
  <a href="https://github.com/amal029/LeanHammerPlusPlus/releases/tag/v0.1.0"><img alt="v0.1.0" src="https://img.shields.io/badge/release-v0.1.0-087d73"></a>
  <a href="LICENSE"><img alt="Apache 2.0" src="https://img.shields.io/badge/license-Apache--2.0-394867"></a>
</p>

<p align="center"><a href="#installation">Installation</a> · <a href="Examples">Examples</a> · <a href="docs/guide.md">User guide</a> · <a href="docs/architecture.md">Architecture</a> · <a href="CONTRIBUTING.md">Contributing</a></p>

**LeanHammer++** is a standalone Lean 4 tactic that can choose an induction, discover a missing helper lemma, prove it, and use it to finish your goal. You can also ask for a proof to paste into your file or take one step and inspect the remaining goals.

The default package needs only Lean and Lake. It runs locally without a model, a solver service, or a Mathlib download.

## A proof that needs a lemma

Define a sequence with two operations. Can the tactic prove that reversing twice gives the original sequence?

```lean
import LeanHammerPlusPlus

set_option maxHeartbeats 2500000
set_option hammerPlusPlus.timeoutMs 30000

namespace Chain

inductive Spine where
  | empty : Spine
  | link : Nat → Spine → Spine
open Spine

def join : Spine → Spine → Spine
  | empty, ys => ys
  | link x xs, ys => link x (join xs ys)

def rev : Spine → Spine
  | empty => empty
  | link x xs => join (rev xs) (link x empty)

theorem rev_rev (xs : Spine) : rev (rev xs) = xs := by
  hammer++

end Chain
```

The interesting part is the induction step. Unfolding `rev` leaves a reversal **around a join**, where the induction hypothesis cannot yet apply. LeanHammer++ discovers and proves the rule

```text
∀ x y : Spine, rev (join x y) = join (rev y) (rev x)
```

and uses it in the final proof. The [example](Examples/LemmaDiscovery.lean) supplies no such rule. A [regression test](Tests/Discovery.lean) inspects the proof term to confirm that it uses a theorem of this exact type.

## Installation

Use the [pinned toolchain](lean-toolchain) in a Lean project and add this dependency to `lakefile.toml`.

```toml
[[require]]
name = "LeanHammerPlusPlus"
git = "https://github.com/amal029/LeanHammerPlusPlus.git"
rev = "v0.1.0"
```

Run `lake update LeanHammerPlusPlus` followed by `lake build LeanHammerPlusPlus`. Open a Lean file in that project and try all three commands.

```lean
import LeanHammerPlusPlus

example (xs ys : List α) :
    (xs ++ ys).reverse = ys.reverse ++ xs.reverse := by
  hammer++

example (n : Nat) : ∃ m : Nat, m > n := by
  hammer++?

example (P Q : Prop) (p : P) (q : Q) : Q ∧ P := by
  hammer++_step
  · exact q
  · hammer++
```

| Tactic | What happens in the editor |
| --- | --- |
| `hammer++` | Closes the focused proposition or fails and restores the proof state. |
| `hammer++?` | Also offers a checked replacement when it can print one. For the witness above, try `exact ⟨n.succ, by omega⟩`. |
| `hammer++_step` | Takes a structural step and exposes the remaining goals. It can also finish an easy proof. |

See the [user guide](docs/guide.md) for `lakefile.lean`, time limits, tracing, and optional integrations.

## Explore the examples

| File | Try it |
| --- | --- |
| [Getting started](Examples/GettingStarted.lean) | Ask for a witness and finish one side of a conjunction by hand. |
| [Algebra](Examples/Algebra.lean) | Rearrange four operands using local associativity and commutativity hypotheses. |
| [Induction](Examples/Induction.lean) | Compare automatic induction with stepping through the tree cases. |
| [Lemma discovery](Examples/LemmaDiscovery.lean) | Inspect the proof of double reversal on a custom sequence. |
| [Program optimization](Examples/Optimization.lean) | Read the rightmost leaf directly instead of building a mirrored tree. |

## How it works

![Quick tactics, typed search, a graph of helper proofs, optional LeanHammer cooperation, and Lean kernel checking](docs/assets/architecture.svg)

The [Stage 9 planner](LeanHammerPlusPlus/Stages/StagePlanner.lean) selects a search strategy from the goal and its context. The proof graph tracks dependencies between conjectures and proved helpers. Lean checks the resulting proof term. The [architecture notes](docs/architecture.md) follow the reversal proof and explain the limits of the search.

## Build and verify

```sh
git clone --branch v0.1.0 https://github.com/amal029/LeanHammerPlusPlus.git
cd LeanHammerPlusPlus
./test.sh
```

With the pinned toolchain installed, these checks run offline. They build the library and examples, test successful and failing calls, audit project theorem dependencies, and replay the imported environment in a fresh Lean kernel. See [verification](docs/verification.md) for the exact checks and optional integration tests.

## Project and license

LeanHammer++ is an independent project. It can cooperate with [LeanHammer](https://github.com/JOSHCLUNE/LeanHammer) when that package is installed and imported. This release packages the interactive Stage 9 planner. Historical research benchmark scores do not measure this release.

Released under the [Apache License 2.0](LICENSE). See [CITATION.cff](CITATION.cff) to cite the software and the [changelog](CHANGELOG.md) for release notes.

## Acknowledgments

Thank you to the Lean community and the developers of LeanHammer, Mathlib, and cvc5.

LeanHammer++ was developed with the help of Astra 6.3.
