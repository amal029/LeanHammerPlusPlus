![LeanHammer++ — Typed proof search for Lean 4](docs/assets/banner.svg)

<p align="center">
  <a href="https://github.com/amal029/LeanHammerPlusPlus/actions/workflows/ci.yml"><img alt="Lean CI" src="https://github.com/amal029/LeanHammerPlusPlus/actions/workflows/ci.yml/badge.svg"></a>
  <a href="lean-toolchain"><img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-245584"></a>
  <a href="https://github.com/amal029/LeanHammerPlusPlus/releases/tag/v0.1.0"><img alt="v0.1.0" src="https://img.shields.io/badge/release-v0.1.0-087d73"></a>
  <a href="LICENSE"><img alt="Apache 2.0" src="https://img.shields.io/badge/license-Apache--2.0-394867"></a>
</p>

<p align="center"><a href="#installation">Installation</a> · <a href="#three-proofs-from-definitions-alone">Examples</a> · <a href="#comparison-with-stock-leanhammer">Comparison</a> · <a href="docs/guide.md">User guide</a> · <a href="docs/architecture.md">Architecture</a> · <a href="CONTRIBUTING.md">Contributing</a></p>

**LeanHammer++** is a standalone Lean 4 tactic that can choose an induction, discover a missing helper lemma, prove it, and use it to finish your goal. You can also ask for a proof to paste into your file or take one step and inspect the remaining goals.

The default package needs only Lean and Lake. It runs locally without a model, a solver service, or a Mathlib download.

## Three proofs from definitions alone

Each example gives LeanHammer++ the definitions and a goal. The entire proof script is `hammer++`. The lemmas below come from the checked proof terms. You can run the linked files in a [checkout of this repository](#build-and-verify).

### 1. Mirroring a tree preserves its accumulated weight

A [weighted tree](Examples/Inputs/G7.lean) has leaves and branches with either two or three children. One traversal adds the weights directly. Another threads an accumulator through the children. Mirroring the tree reverses their order at every branch.

```lean
theorem flip_accumulate (v : Count) (t : Tree) :
    accumulate (flipTree t) v = plus v (weight t) := by
  hammer++
```

Even addition is defined from scratch on unary numbers. The planner proves a lemma relating the traversals **for every starting value**, then uses the laws of this particular addition to rearrange the sums. Five distinct generated statements occur in the proof.

```text
∀ (t : Tree) (v : Count), accumulate t v = plus (weight t) v
∀ x,     plus x .zero = x
∀ x y,   plus x (.succ y) = .succ (plus x y)
∀ x y z, plus (plus x y) z = plus x (plus y z)
∀ x y,   plus x y = plus y x
```

[Run the tree proof](Examples/TwoThree.lean) · [Check its dependencies](Tests/Showcase.lean)

### 2. A tail-recursive reverse matches the specification

The [recursive call](Examples/Inputs/G5.lean) moves one element onto the accumulator. An induction hypothesis about an empty accumulator alone cannot handle that call.

```lean
theorem tail_reverse (xs : Spine) :
    revAcc xs .empty = rev xs := by
  hammer++
```

LeanHammer++ generalizes the empty accumulator to an arbitrary suffix. The proof uses these three generated lemmas.

```text
∀ xs acc, revAcc xs acc = join (rev xs) acc
∀ xs,     join xs .empty = xs
∀ x y z,  join (join x y) z = join x (join y z)
```

[Run the reversal proof](Examples/TailReverse.lean) · [Inspect all generated lemmas](benchmarks/reference/helpers.csv)

### 3. Fuse indexing and summation

[Program optimization problem 3.13](Examples/Inputs/P313.lean) asks whether two programs compute the same weighted sum. On `[a, b, c]`, the result is `0·a + 1·b + 2·c`. The first program builds an indexed list. The second computes a pair of totals in one recursive definition.

```lean
theorem indexed_sum (xs : D3) : f10 xs = f16 xs := by
  hammer++
```

Increasing every index by one adds **the sum of the values** to the weighted total. In this optional example, cvc5 proposes a recursive function `sum` that ignores the indices. LeanHammer++ proves how the two totals change, then proves a single invariant about both results. With [readable names for the numbered functions](benchmarks/README.md#reading-problem-313), the key generated lemmas are

```text
∀ ys, sum (shift ys)      = sum ys
∀ ys, weighted (shift ys) = weighted ys + sum ys
∀ xs, weighted (index xs) = fst (fold xs) ∧ sum (index xs) = snd (fold xs)
```

[Run the optional proof](Examples/Optional/IndexedSum.lean) · [Check the synthesized function and invariant](Tests/Optional/IndexedSum.lean)

## Comparison with stock LeanHammer

On eight selected examples, **stock LeanHammer proved 2/8 and standalone LeanHammer++ proved 7/8**. Enabling both together solved the same seven. The planner supplied every winning proof in the combined configuration.

| Goal | Stock LeanHammer | LeanHammer++ | LeanHammer++ with LeanHammer |
| --- | ---: | ---: | ---: |
| [G1 · Existential witness](Examples/GettingStarted.lean) | 2.691 s | 0.308 s | 2.934 s |
| [G2 · Double reversal](Examples/LemmaDiscovery.lean) | Timeout | 2.822 s | 6.703 s |
| [G3 · Commutative semigroup](Examples/Algebra.lean) | 2.807 s | 0.052 s | 1.639 s |
| [G4 · Mirroring twice](Examples/Induction.lean) | Timeout | 0.055 s | 1.925 s |
| [G5 · Tail-recursive reversal](Examples/TailReverse.lean) | Timeout | 0.323 s | 2.940 s |
| [G6 · Parallel tree sum](Examples/Inputs/G6.lean) | Timeout | Open | Timeout |
| [G7 · Mirrored tree accumulator](Examples/TwoThree.lean) | Timeout | 0.561 s | 3.002 s |
| [G8 · Unary multiplication commutes](Examples/Inputs/G8.lean) | Timeout | 18.578 s | 22.546 s |
| **Verified** | **2/8** | **7/8** | **7/8** |
| [Separate · Problem 3.13](Examples/Optional/IndexedSum.lean) | Timeout | 1.109 s | 3.846 s |

One run per configuration and goal on an Apple M3 Max, with a **120-second limit** on theorem elaboration. The clock includes premise selection and excludes imports and offline checks. Only the two LeanHammer++ configurations enabled auxiliary-function synthesis for 3.13. Stock LeanHammer retained its usual solver portfolio.

All **18 completed proofs** passed independent offline Lean replay. On G6 the planner conjectured the useful accumulator invariant but could not prove it. The standalone search ended after 116.599 seconds. A timeout means no proof completed within budget. The small, handpicked panel cannot establish general coverage or a speed advantage.

A [fresh run with the public runner](benchmarks/reproduction/trials.csv) reproduced every per-goal outcome and the same helper statements in all successful proofs. The table reports the original measurements.

[Reproduce all 27 trials](benchmarks/README.md) · [Per-trial diagnostics](benchmarks/reference/trials.csv) · [147 helper declarations and dependencies](benchmarks/reference/helpers.csv)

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
git clone https://github.com/amal029/LeanHammerPlusPlus.git
cd LeanHammerPlusPlus
./test.sh
```

With the pinned toolchain installed, these checks run offline. The two standalone examples above are included. See the [benchmark guide](benchmarks/README.md) to run the optional cvc5 example or the full comparison. They build the library and examples, test successful and failing calls, audit project theorem dependencies, and replay the imported environment in a fresh Lean kernel. See [verification](docs/verification.md) for the exact checks and optional integration tests.

## Project and license

LeanHammer++ is an independent project. It can cooperate with [LeanHammer](https://github.com/JOSHCLUNE/LeanHammer) when that package is installed and imported. This release packages the interactive Stage 9 planner. Historical research benchmark scores do not measure this release.

Released under the [Apache License 2.0](LICENSE). See [CITATION.cff](CITATION.cff) to cite the software and the [changelog](CHANGELOG.md) for release notes.

## Acknowledgments

Thank you to the Lean community and the developers of LeanHammer, Mathlib, and cvc5.

LeanHammer++ was developed with the help of Astra 6.3.
