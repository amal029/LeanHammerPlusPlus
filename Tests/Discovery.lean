import Examples.LemmaDiscovery

/-! Check what the proof actually uses, independently of trace messages and
    the order in which the planner happened to name the helpers. -/
namespace DiscoveryTest
open Lean Meta Elab Command Chain

private def needed : Prop :=
  ∀ x y : Spine, rev (join x y) = join (rev y) (rev x)

run_cmd liftTermElabM do
  let .thmInfo thm ← getConstInfo ``Chain.rev_rev | throwError "Expected a proof"
  for dep in thm.value.getUsedConstants do
    let .thmInfo aux ← getConstInfo dep | continue
    if ← isDefEq aux.type (mkConst ``needed) then
      logInfo m!"The reverse proof uses {dep} : {aux.type}"
      return
  throwError "No reverse-of-join helper in the proof of rev_rev"

end DiscoveryTest
