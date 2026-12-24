# Inside the Stage 9 planner

[Home](../README.md) · [User guide](guide.md) · [Verification](verification.md)

![Control flow from the goal through quick tactics or the Stage 9 planner to the Lean kernel](assets/architecture.svg)

## Follow a proof

In [LemmaDiscovery.lean](../Examples/LemmaDiscovery.lean), induction on `xs` gives an empty case and a link case. The empty case reduces by the definition of `rev`. For a link, the induction hypothesis is `rev (rev xs) = xs`. After unfolding the inner reversal the left side is

```text
rev (join (rev xs) (link x empty))
```

A rewrite by the induction hypothesis cannot reach across `join`. A useful conjecture abstracts the two arguments of the join. Once the planner proves `rev (join a b) = join (rev b) (rev a)`, the left side becomes

```text
join (rev (link x empty)) (rev (rev xs))
```

Now the induction hypothesis applies. The other argument reduces to a singleton, and joining that singleton to `xs` gives `link x xs`. The [dependency regression](../Tests/Discovery.lean) checks that the resulting term actually refers to a theorem with the generalized type.

## What executes

1. **Focus and snapshot.** The [front end](../LeanHammerPlusPlus/Tactic.lean) saves the initial proof state, isolates one proposition, and optionally tries quick tactics. A partial result cannot win a full search.
2. **Select a strategy.** The [planner](../LeanHammerPlusPlus/Stages/StagePlanner.lean) inspects the target and available laws. It delegates to [algebra](../LeanHammerPlusPlus/AlgITP/Algebra.lean), [datatypes](../LeanHammerPlusPlus/AlgITP/Datatype.lean), or [logic](../LeanHammerPlusPlus/Stages/Logic.lean). The [induction code](../LeanHammerPlusPlus/InductiveCore.lean) considers variables and recursors.
3. **Track dependencies.** The [proof graph](../LeanHammerPlusPlus/ProofGraph.lean) records the goal, conjectures, refinements and available proofs. The planner can return to an earlier obligation after a helper becomes available. A proposed helper creates work that still requires a proof.
4. **Cooperate when enabled.** The [coordinator](../LeanHammerPlusPlus/Cooperative.lean) isolates the tactic branches. With `Hammer` imported, checked helper declarations can be offered to a cooperating search. An optional [cvc5 interface](../LeanHammerPlusPlus/AlgITP/Discovery.lean) proposes candidates for selected recursive patterns.
5. **Commit and check.** The front end rejects unresolved metavariables, incomplete proofs and mismatched types. It calls `Lean.Meta.checkWithKernel` on the proof in its local context. On failure it restores the original tactic state. In suggestion mode it also tries replacing the search with a short script or a printable term.

`hammer++_step` deliberately exposes intermediate goals, so the enclosing Lean proof must still close them. The graph and exchange state are scoped to the invocation. No historical benchmark library is loaded by the default package.

## What the guarantees cover

[Planner/Needs.lean](../LeanHammerPlusPlus/Planner/Needs.lean) proves properties of sufficient helper sets on a fixed finite graph. These include sufficiency, completeness relative to the admissible candidates, inclusion minimality, and how new facts affect the result. The live planner can miss a useful conjecture or run out of time. The finite graph results do not imply completeness for arbitrary Lean propositions.

[LibrarySoundness.lean](../LeanHammerPlusPlus/LibrarySoundness.lean) formalizes conditions for retrieval, application, and reuse. As in other Lean proofs, imported axioms matter. The [release checks](verification.md) audit theorem dependencies and replay declarations in a fresh environment.

## Inspect a search locally

After `lake build`, run the following command from the repository root. It appends JSON lines to the requested file.

```sh
HAMMERPP_GRAPH="$PWD/.lake/reversal.jsonl" lake env lean -j1 Examples/LemmaDiscovery.lean
```

Look for target and conjecture nodes, then follow helper events. A candidate event alone does not show that the final proof used it. Check the resulting proof term for that. Graph traces can contain local declarations and goal text. Review them before sharing.
