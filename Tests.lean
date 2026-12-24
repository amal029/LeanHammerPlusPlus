import Tests.Showcase
import Tests.Discovery
import Tests.Baselines
import Tests.Interface
import Tests.Session
import Tests.Replay

/-! Check every project theorem in the imported modules, including auxiliary
    declarations introduced during elaboration. A kernel replay by itself
    does not reject a theorem that depends on `sorryAx`. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut total := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless [`LeanHammerPlusPlus, `Examples, `Tests].any (·.isPrefixOf mod) do continue
    for c in data.constants do
      if c.isAxiom then throwError "Unexpected axiom {c.name} in {mod}"
      unless c matches .thmInfo _ do continue
      total := total + 1
      for ax in ← Lean.collectAxioms c.name do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "{c.name} depends on unexpected axiom {ax}"
  unless total > 0 do throwError "No project theorems found"
  logInfo m!"Axiom audit passed for {total} theorem declarations."
