import Lean
import Lean.Replay
import Lean.Util.CollectAxioms
open Lean

private def helper (n : Name) : Bool :=
  n.toString.contains ".lhHelper" || n.toString.contains ".generated_helper"

/-- Replay each bundle from the same clean environment, never sharing fresh
    declarations between archives or between the compared configurations. -/
private unsafe def checkOne (base : Environment) (path : System.FilePath) (name : Name) : IO Json := do
  let (data, _) ← readModuleData path
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  for c in data.constants do
    if c.isUnsafe || c.isPartial || c.isAxiom || base.contains c.name || fresh.contains c.name then
      throw <| IO.userError s!"unexpected declaration {c.name}"
    if c.type.hasMVar || c.type.hasFVar || c.type.hasSorry then
      throw <| IO.userError s!"bad type {c.name}"
    if let some v := c.value? (allowOpaque := true) then
      if v.hasMVar || v.hasFVar || v.hasSorry then throw <| IO.userError s!"incomplete {c.name}"
    fresh := fresh.insert c.name c
  let some (.thmInfo th) := fresh[name]? | throw <| IO.userError s!"missing {name}"
  let env := Environment.ofKernelEnv (← base.toKernelEnv.replay fresh)
  let ctx : Core.Context := {fileName := "<offline>", fileMap := default}
  let axioms ← (collectAxioms name : CoreM (Array Name)).toIO' ctx {env}
  unless axioms.all (fun a => [`propext, `Classical.choice, `Quot.sound].contains a) do
    throw <| IO.userError s!"unexpected axioms {axioms}"
  let mut pending := [name]
  let mut seen : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if seen.contains n then continue
    let some i := fresh[n]? | continue
    seen := seen.insert n
    pending := i.type.getUsedConstants.toList ++ pending
    if let some v := i.value? (allowOpaque := true) then
      pending := v.getUsedConstants.toList ++ pending
  let direct := th.value.getUsedConstants.filter helper
  let deps := th.value.getUsedConstants.filter (fun n => fresh.contains n)
  let helpers := seen.toList.filter helper
  let mut fields := [("name",toJson name.toString), ("path",toJson path.toString),
    ("verified",toJson true),("axioms",toJson (axioms.map Name.toString)),
    ("typeHash",toJson (hash th.type).toNat),("proofHash",toJson (hash th.value).toNat),
    ("constants",toJson fresh.size),("localDeps",toJson (deps.map Name.toString)),
    ("direct",toJson (direct.map Name.toString)),("reachable",toJson (helpers.map Name.toString))]
  if name == `Trial.result || helper name then
    fields := fields ++ [("type",toJson (toString th.type)), ("proof",toJson (toString th.value)),
                         ("usedConstants",toJson (th.value.getUsedConstants.map Name.toString))]
  return Json.mkObj fields

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [modules,dir,mode] := args | throw <| IO.userError "expected imports, path and mode"
  let imports := (modules.splitOn ",").toArray.map fun n => ({module:=n.toName} : Import)
  Lean.withImportModules imports {} fun base => do
    let folder := System.FilePath.mk dir
    let mut targets := #[]
    if mode == "target" then targets := targets.push (folder / "Trial.olean",`Trial.result)
    for sub in ["helpers", "certificates"] do
      for file in ← (folder / sub).readDir do
        if file.path.extension == some "olean" then
          targets := targets.push (file.path, (file.fileName.dropEnd 6).toString.toName)
    for (file,n) in targets do
      try IO.println (← checkOne base file n).compress
      catch ex =>
        IO.println (Json.mkObj [("name",toJson n.toString), ("path",toJson file.toString),
          ("verified",toJson false),("error", toJson (toString ex))]).compress
