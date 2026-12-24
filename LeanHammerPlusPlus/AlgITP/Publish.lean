import LeanHammerPlusPlus.AlgITP.Certificate
open Lean Meta

namespace LeanHammerPlusPlus.AlgITP.Store

private def save (file : System.FilePath) (cs : Array ConstantInfo) : MetaM Unit := do
  let data : ModuleData := { isModule := false, imports := #[], constants := cs, constNames := cs.map (·.name), extraConstNames := #[], entries := #[] }
  let tmp := file.addExtension "tmp"
  saveModuleData tmp cs[0]!.name data
  IO.FS.rename tmp file

private def collect (raw : Source) : MetaM (Array ConstantInfo) := do
  let (data, _) ← readModuleData raw.path
  let env ← getEnv
  let mut todo := #[raw.name.toName]
  let mut seen : Std.HashSet Name := {}
  let mut out := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n || (env.getModuleIdxFor? n).isSome then continue
    let some c := data.constants.find? (·.name == n) | throwError "missing declaration {n}"
    unless safe c do throwError "unsafe declaration {n}"
    seen := seen.insert n
    out := out.push c
    todo := todo ++ c.type.getUsedConstants ++ (c.value? (allowOpaque := true)).get!.getUsedConstants
  let some (.thmInfo _) := out[0]? | throwError "the input was not a theorem"
  return out

private def inScope (s : String) (n : Name) : Bool := n.toString.startsWith (s ++ ".")

/-- Inline private proof dependencies so that a generalized proof has no
    hidden commitment to a source theorem or to a source carrier. -/
private partial def expand (scope : String) (cs : Array ConstantInfo) (e : Expr) (fuel : Nat) : MetaM Expr := do
  if fuel == 0 then throwError "recursive proof dependency"
  let mut result := e
  for n in e.getUsedConstants do
    if inScope scope n then continue
    let some c := cs.find? (·.name == n) | continue
    unless c.levelParams.isEmpty do throwError "polymorphic local declaration {n}"
    let value ← expand scope cs (c.value? (allowOpaque := true)).get! (fuel-1)
    result := result.replace fun x => if x.isConstOf n then some value else none
  return result

private def info (cs : Array ConstantInfo) (n : Name) : MetaM ConstantInfo := do
  if let some c := cs.find? (·.name == n) then return c
  getConstInfo n

private def describe (c : ConstantInfo) : MetaM (Nat × Slot) := do
  let label := String.intercalate "." ((c.name.toString.splitOn ".").drop 1)
  let role ← match c with
    | .inductInfo _ => pure (0,"type")
    | .ctorInfo _ => pure (1,"constructor")
    | .recInfo _ => pure (3,"recursor")
    | .thmInfo _ => pure (4,"law")
    | .defnInfo _ =>
      if label.endsWith ".casesOn" || label.endsWith ".recOn" then pure (3,"recursor")
      else if c.name.getRoot == `AlgITP || (label.startsWith "f" && !label.contains ".") then pure (2,"operator")
      else throwError "unsupported definition {label}"
    | _ => throwError "unsupported primitive {label}"
  return (role.1,⟨label,role.2⟩)

private def subst (e : Expr) (symbols args : Array Expr) : Expr :=
  e.replace fun x => if x.isConst then (symbols.idxOf? x).bind (args[·]?) else none

private partial def abstractProof (syms domains : Array Expr) (body type : Expr)
    (args : Array Expr := #[]) : MetaM (Expr × Expr) := do
  if args.size == syms.size then
    let target ← mkForallFVars args (subst type syms args)
    let value ← mkLambdaFVars args (subst body syms args)
    return (target,value)
  let dom := subst domains[args.size]! syms args
  withLocalDeclD (.mkSimple s!"param{args.size}") dom fun x =>
    abstractProof syms domains body type (args.push x)

/-- The concrete term used for new publication, before any signature
    constants are replaced. Exposed for archival comparison. -/
def expandedBody (scope : String) (cs : Array ConstantInfo) : MetaM Expr := do
  let some (ConstantInfo.thmInfo c) := cs[0]? | throwError "missing original theorem"
  expand scope cs c.value 80

/-- The publisher admits a generalized theorem only after checking its
    certificate against the expanded proof of the original statement. -/
def liftProof (raw : Source) (cs : Array ConstantInfo) :
    MetaM (ConstantInfo × Array Slot × Array Symbol) := do
  let c := cs[0]!
  unless c.levelParams.isEmpty do throwError "universe polymorphic theorem"
  let body ← expandedBody raw.scope cs
  let mut todo := #[c.type,body]
  let mut fields : Array (Nat × Slot × Expr × Expr) := #[]
  let mut seen : Std.HashSet Expr := {}
  while !todo.isEmpty do
    let e := todo[0]!
    todo := todo.extract 1 todo.size
    for n in e.getUsedConstants do
      if !(inScope raw.scope n) then continue
      let some sym := e.find? (·.isConstOf n) | continue
      if seen.contains sym then continue
      seen := seen.insert sym
      let decl ← info cs n
      let (order,slot) ← describe decl
      let dom := decl.type.instantiateLevelParams decl.levelParams sym.constLevels!
      fields := fields.push (order,slot,sym,dom)
      todo := todo.push dom
  let mut waiting := (fields.toList.mergeSort fun a b => a.1 <= b.1).toArray
  let mut sorted := fields.extract 0 0
  -- Dependent indices and operations can occur in other slot domains.
  while !waiting.isEmpty do
    let some j := waiting.findIdx? (fun row =>
        !(row.2.2.2.getUsedConstants.any (fun n => waiting.any (fun v => v.2.2.1.isConstOf n))))
      | throwError "cyclic signature"
    sorted := sorted.push waiting[j]!
    waiting := waiting.eraseIdx! j
  let slots := sorted.map (·.2.1)
  unless slots.any (·.role=="type") && slots.any (·.role=="operator") do throwError "no operation or type"
  let symbols := sorted.map (·.2.2.1)
  let (type,value) ← abstractProof symbols (sorted.map (·.2.2.2)) body c.type
  if (type.getUsedConstants ++ value.getUsedConstants).any (fun n =>
      n.toString.startsWith "Scope" || n.toString.startsWith "HAMMERPP_") then
    throwError "source symbol survived abstraction"
  -- Check the abstract proof and its round trip independently.
  checkWithKernel value
  unless ← isDefEq (← inferType value) type do throwError "abstract conclusion mismatch"
  let mut restored := type
  for symbol in symbols do
    unless restored.isForall do throwError "missing parameter"
    restored := restored.bindingBody!.instantiate1 symbol
  unless ← isDefEq restored c.type do throwError "failed round trip"
  let name := Name.mkSimple s!"LHGeneric_{raw.idx}"
  let packet := ConstantInfo.thmInfo {name,levelParams:=[],type,value}
  let row : Entry := {source:=raw,original:=c.name.toString,generic:=name.toString,slots}
  let publicArgs := sorted.map fun (_,slot,term,dom) =>
    Symbol.mk term (clean dom) slot.label slot.role
  -- Equations generated on demand can be stored in the original packet.
  -- Obtain the public declarations again in the current environment.
  for s in publicArgs do
    if s.role == "law" && !(← getEnv).contains s.term.constName! then
      let _ ← getEqnsFor? s.term.constName!.getPrefix
  let _ ← Generalization.certify row packet publicArgs c.type (some body)
  return (packet,slots,publicArgs)

def publish (sources : Array Source) (base : System.FilePath) : MetaM Unit := do
  let path := base / "proofs"
  IO.FS.createDirAll path
  let mut index : Array Entry := #[]
  let mut originals : Std.HashMap Expr String := {}
  let mut generics : Std.HashMap Expr ConstantInfo := {}
  for src in sources do
    let cs ← collect src
    let type := cs[0]!.type
    -- Trial names are local to an input. Give each published theorem a global ID.
    let label := s!"LibraryOriginal_{src.idx}"
    let original := originals.getD (clean type) label
    if original == label then
      let ConstantInfo.thmInfo head := cs[0]! | throwError "missing theorem"
      let renamed := cs.set! 0 (ConstantInfo.thmInfo {head with name:=Name.mkSimple label})
      save (path / (original ++ ".olean")) renamed
      originals := originals.insert (clean type) original
    let mut entry : Entry := {source:=src,original, symbols := (type.getUsedConstants.filter (inScope src.scope)).map (·.toString)}
    let mut why := ""
    let mut statement := ""
    let result ← tryCatchRuntimeEx (do
        unless src.scope.startsWith "Scope" || src.scope == "AlgITP" do throwError "public telescope, no scoped signature"
        return Except.ok (← liftProof src cs))
      (fun ex => do return Except.error ((← ex.toMessageData.toString).take 180).toString)
    match result with
    | .error reason => why := reason
    | .ok (schema,slots,syms) =>
      let key := clean schema.type
      let representative := generics.getD key schema
      let generic := representative.name.toString
      let candidate := {entry with generic,slots,fingerprint:=toString (hash key)}
      if !generics.contains key then
        save (path / (generic ++ ".olean")) #[schema]
        generics := generics.insert key schema
      else
        -- Canonical rows can share a statement but use different proof terms.
        -- The selected representative must work with this source mapping.
        let _ ← Generalization.certify candidate representative syms type
      entry := candidate
      statement := (← ppExpr schema.type).pretty
    index := index.push entry
    let mut indexKeys := type.getUsedConstants
    if src.scope == "AlgITP" && type.isConst then
      if let some decl := (← getEnv).find? type.constName! then
        if let some defn := decl.value? then
          indexKeys := indexKeys ++ defn.getUsedConstants
    IO.println ("PUBLISH " ++ (Json.mkObj [("id",toJson src.idx),("original",toJson original),
      ("schema",toJson entry.generic),("reason",toJson why),("type",toJson (← ppExpr type).pretty),
      ("keys",toJson (indexKeys.map Name.toString)),("abstract",toJson statement)]).compress)
  IO.FS.writeFile (base / "index.json") (toJson index).compress

end LeanHammerPlusPlus.AlgITP.Store
