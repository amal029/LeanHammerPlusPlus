import LeanHammerPlusPlus.AlgITP.Equality

/- Diagnostic hints cannot insert propositions in the queue, run a tactic or
   supply a proof. The only source of usable lemmas is the checked bank. -/
open Lean Meta
namespace LeanHammerPlusPlus.AlgITP.Oracle

structure Head where
  label : String
  shape : String
  root : Bool
  deriving FromJson, Inhabited

structure Action where
  parent : String
  atGoal : String
  label : String
  args : Array (Array String)
  backward : Bool
  deriving FromJson, Inhabited

structure SplitHint where
  parent : String
  atGoal : String
  slot : Nat
  ind : Bool
  deriving FromJson, Inhabited

structure Guide where
  level : Nat := 0
  heads : Array Head := #[]
  actions : Array Action := #[]
  plans : Array SplitHint := #[]
  deriving FromJson, Inhabited

def load : IO Guide := do
  let some path ← IO.getEnv "HAMMERPP_ORACLE" | return {}
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let g : Guide ← IO.ofExcept (fromJson? json)
  unless (← IO.getEnv "HAMMERPP_ORACLE_LEVEL") == some (toString g.level) &&
      g.level >= 1 && g.level <= 3 && (g.level >= 2 || g.actions.isEmpty) &&
      (g.level == 3 || g.plans.isEmpty) do
    throw <| IO.userError "invalid guidance level"
  return g

def record (stage status detail : String) (key := "") : MetaM Unit := do
  logSearchEvent (Json.mkObj [("phase", toJson ("oracle." ++ stage)), ("status", toJson status),
    ("gap", toJson key), ("detail", toJson detail)])

/-- Anonymous operators take the carrier as the first argument. Rename remaining
    variables in order of first occurrence so that binder names do not matter. -/
private partial def encode (e : Expr) : StateM (Array Expr) String := do
  let e := e.consumeMData
  if e.isBVar || e.isFVar then
    let vs ← get
    if let some k := vs.idxOf? e then return "@" ++ toString k
    set (vs.push e)
    return "@" ++ toString vs.size
  let some (.str _ sym) := e.getAppFn.constName? | return "?"
  let args := e.getAppArgs
  let mut result := sym
  for a in args.extract 1 args.size do
    result := result ++ " " ++ (← encode a)
  return result

structure View where
  key : String
  vars : Array Expr
  left : Expr
  right : Expr
  rev : Bool
  deriving Inhabited

partial def views (type : Expr) : Array View := Id.run do
  if type.isForall then return views type.bindingBody!
  if !type.isAppOfArity ``Eq 3 then return #[]
  let a := type.getAppArgs
  return #[false,true].map fun rev =>
    let (l,r) := if rev then (a[2]!,a[1]!) else (a[1]!,a[2]!)
    let (ls,vs) := (encode l).run #[]
    let (rs,vs) := (encode r).run vs
    ⟨ls ++ "=" ++ rs,vs,l,r,rev⟩

def Guide.identify (g : Guide) (ty : Expr) : Option Head := Id.run do
  if g.level == 0 then return none
  for v in views ty do
    if let some h := g.heads.find? (·.shape == v.key) then return some h
  return none

abbrev Labels := Array (Name × Head)

def prioritize (bank : Array Name) (labels : Labels) : Array Name := Id.run do
  if labels.isEmpty then return bank
  let classify := fun (n : Name) =>
    match labels.find? (·.1 == n) with
    | some (_,h) => if h.root then 0 else 1
    | none => 2
  return (bank.toList.mergeSort fun a b => classify a <= classify b).toArray

def splits (g : Guide) (goal : MVarId) (choices live : Array (LocalDecl × Bool)) :
    MetaM (Array (LocalDecl × Bool)) := do
  if g.level < 3 then return choices
  for v in views (← goal.getType) do
    let some hint := g.plans.find? (·.atGoal == v.key) | continue
    let some x := v.vars[hint.slot]? | continue
    let some (d,recOK) := live.find? (fun (d,_) => d.toExpr == x) | continue
    if hint.ind && !recOK then continue
    let oldRank := choices.findIdx (fun (m,b) => d.fvarId == m.fvarId && b == hint.ind)
    record "plan" (if hint.ind then "induction" else "cases")
      s!"{hint.parent} slot {hint.slot} original {oldRank}/{choices.size}" v.key
    return #[(d,hint.ind)] ++ choices.filter (fun (m,b) => d.fvarId != m.fvarId || b != hint.ind)
  return choices

private partial def parseArg (tokens : Array String) (pos : Nat) (ns : Name) (z : Expr)
    (vs : Array Expr) : MetaM (Expr × Nat) := do
  let some tok := tokens[pos]? | throwError "incomplete recipe"
  let some i := (tok.drop 1).toString.toNat? | throwError "not a data symbol"
  if tok.startsWith "@" then
    let some x := vs[i]? | throwError "index"
    return (x,pos+1)
  unless tok.startsWith "f" || tok.startsWith "c" do throwError "not a data symbol"
  let path := if tok.startsWith "c" then Name.str ns ("D" ++ toString (i/2)) else ns
  let constant := Name.str path tok
  let info ← getConstInfo constant
  let mut arg := mkApp (mkConst constant) z
  let mut j := pos + 1
  let mut ty := info.type.bindingBody!
  while ty.isForall do
    let (x,k) ← parseArg tokens j ns z vs
    arg := mkApp arg x
    j := k
    ty := ty.bindingBody!
  return (arg,j)

def applyRecipe (schema : Expr) (head : Head) (v : View) (a : Action) : MetaM Expr := do
  let some scheme := (views (← inferType schema)).find? (·.key == head.shape)
    | throwError "unmatched checked helper"
  let some carrier := #[v.left,v.right].find? (fun e => e.isApp && e.getAppFn.isConst)
    | throwError "no carrier"
  let z := carrier.getAppArgs[0]!
  let dtype := (← inferType carrier).getAppFn.constName?.getD .anonymous
  let ns := dtype.getPrefix
  let mut proof := schema
  let mut ty ← inferType schema
  let count := ty.getForallArity
  unless a.args.size == scheme.vars.size do throwError "argument arity"
  for i in [:count] do
    let mut actual := z
    unless ty.bindingDomain!.isSort do
      let some k := scheme.vars.idxOf? (mkBVar (count-1-i)) | throwError "unused variable"
      let tokens := a.args[k]!
      let (value,consumed) ← parseArg tokens 0 ns z v.vars
      unless consumed == tokens.size do throwError "unused argument tokens"
      actual := value
    unless ← isDefEq (← inferType actual) ty.bindingDomain! do throwError "typed argument mismatch"
    proof := mkApp proof actual
    ty := ty.bindingBody!.instantiate1 actual
  if (scheme.rev != a.backward) != v.rev then proof ← mkEqSymm proof
  check proof
  unless !proof.hasMVar && !proof.hasSorry do throwError "incomplete instance"
  return proof

def instances (g : Guide) (target : Expr) (labels : Labels) : MetaM (Array EquationRule) := do
  if g.level < 2 || labels.isEmpty then return #[]
  for view in views target do
    let actions := g.actions.filter (·.atGoal == view.key)
    if actions.isEmpty then continue
    let mut result : Array EquationRule := #[]
    for a in actions do
      let some (name,h) := labels.find? (·.2.label == a.label) | continue
      try
        let proof ← applyRecipe (← mkConstWithFreshMVarLevels name) h view a
        if result.any (fun r => r.proof == proof) then continue
        record "instance" (if a.backward != view.rev then "reverse" else "forward")
          s!"{a.parent} {a.label} {(← ppExpr (← inferType proof)).pretty}" view.key
        result := result.push ⟨name,proof⟩
      catch e =>
        record "instance" "rejected" s!"{a.parent} {a.label} {← e.toMessageData.toString}" view.key
    return result
  return #[]

end LeanHammerPlusPlus.AlgITP.Oracle
