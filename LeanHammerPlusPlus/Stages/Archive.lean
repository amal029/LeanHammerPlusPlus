import LeanHammerPlusPlus.AlgITP.Datatype
import LeanHammerPlusPlus.AlgITP.Algebra
open Lean Meta Elab Tactic
namespace LeanHammerPlusPlus.Stages
open AlgITP

/-- Other arms never see these entries. Algebra has its own law matcher.
For hard families only prior proofs from the same public scope are eligible.
Datatype retrieval handles parameterized interpretations separately. -/
private def retain (label : String) (e : Store.Entry) (why : String) (n : Name := .anonymous) : MetaM Unit :=
  logSearchEvent <| Json.mkObj [("phase",toJson "archive"),("status",toJson label),
    ("gap",toJson e.source.goal),("detail",toJson (Json.mkObj [("packet",toJson e.original),
      ("name",toJson n.toString),("reason",toJson why)]).compress)]

def fromArchive (mode : String) (goal : MVarId) : TacticM Bool := goal.withContext do
  let some dir ← IO.getEnv "HAMMERPP_LIBRARY_DIR" | return false
  if mode == "datatype" then return false
  if (← IO.getEnv "HAMMERPP_LIBRARY_POLICY") == some "empty" then return false
  let base := System.FilePath.mk dir
  let rows : Array Store.Entry ← IO.ofExcept (fromJson? (← IO.ofExcept (Json.parse (← IO.FS.readFile (base / "index.json")))))
  let mut seen : Std.HashSet String := {}
  let mut names := #[]
  let t ← goal.getType
  let start ← IO.monoMsNow
  for e in rows.reverse do
    if (← IO.monoMsNow) > start+1450 || names.size >= 42 then break
    if seen.contains e.original then continue
    seen := seen.insert e.original
    let prior ← Tactic.saveState
    try
      let cs ← Store.loadPacket base e.original
      let ty := cs[0]!.type
      if Store.clean t == Store.clean ty then
        retain "excluded" e "identical goal"
        continue
      let imported ← Store.install cs cs[0]!.name
      let decl ← getConstInfo imported
      let aliasName ← mkAuxDeclName `lhHelperReuse
      let value := mkConst imported (decl.levelParams.map Level.param)
      addDecl (.thmDecl {name:=aliasName, levelParams:=decl.levelParams, type:=decl.type, value})
      archiveHelper aliasName
      if mode == "algebra" then
        -- Only this tactic's view of the library may include trial-local names.
        -- Do not add a persistent entry or write the main thread's extension.
        modifyEnv fun env => PersistentEnvExtension.modifyState libraryExt env
          (fun (exports, entries) => (exports, entries.push ⟨aliasName, `unconditional, true⟩))
          (asyncMode := .local)
        unless (libraryExt.getState (← getEnv)).any (·.lemma == aliasName) do
          throwError "the planner cannot see this local lemma"
      names := names.push aliasName
      retain "installed" e "closed telescope" aliasName
    catch ex =>
      prior.restore
      retain "rejected" e ((← ex.toMessageData.toString).take 160).toString
  if names.isEmpty || mode == "algebra" then return false
  let prior ← Tactic.saveState
  let ok ← tryCatchRuntimeEx (do
    let mut rules : SimpTheorems := {}
    for n in names do
      try rules ← rules.addConst n catch _ => pure ()
    let ctx ← Simp.mkContext {maxSteps := 260} #[rules] (← getSimpCongrTheorems)
    let (child,_) ← simpTarget goal ctx
    if let some g := child then g.refl
    pure true) (fun _ => pure false)
  unless ok do prior.restore
  return ok
end LeanHammerPlusPlus.Stages
