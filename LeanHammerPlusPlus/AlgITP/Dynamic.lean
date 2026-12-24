import LeanHammerPlusPlus.AlgITP.Persistent

open Lean Meta

namespace LeanHammerPlusPlus.AlgITP.Dynamic

/-- Each entry is a possible interpretation, not a theorem assumption.
    Only the public symbols and the uninstantiated proof packet survive backtracking. -/
structure Rule where
  id : Nat
  offer : Store.Offer
  lhs : Expr
  rhs : Expr
  name : Name
  root : Bool
  weight : Nat
  backwards : Bool
  deriving Inhabited

structure Index where
  dir : System.FilePath
  rules : Array Rule
  archived : IO.Ref (Std.HashSet Name)
  queries : IO.Ref Nat
  deadline : Nat

private def emit (status : String) (fields : List (String × Json)) : MetaM Unit :=
  logSearchEvent (Json.mkObj [("phase",toJson "dynamic"),("status",toJson status),
    ("gap",toJson ""),("detail",toJson (Json.mkObj fields).compress)])

private partial def size : Expr → Nat
  | .app f a => 1 + size f + size a
  | _ => 1

private partial def body : Expr → Expr
  | .forallE _ _ b _ => body b
  | .mdata _ b => body b
  | e => e

def prepare (offers : Array Store.Offer) (root : Array Name) (key : Expr → Expr)
    (deadline : Nat) : MetaM Index := do
  let some dir ← IO.getEnv "HAMMERPP_LIBRARY_DIR" | throwError "missing library"
  let owner ← mkAuxDeclName `lhHelperDynamic
  let mut existing : Std.HashMap Expr Name := {}
  for n in root do
    existing := existing.insert (key (← getConstInfo n).type) n
  let mut seen : Std.HashSet Expr := {}
  let mut rules := #[]
  for offer in offers do
    let k := key offer.type
    if seen.contains k then continue
    let eq := body offer.type
    unless eq.isAppOfArity ``Eq 3 do continue
    seen := seen.insert k
    let id := rules.size
    let n := existing.getD k (owner ++ Name.mkSimple s!"rule{id}")
    let type ← if existing.contains k then pure (← getConstInfo n).type else pure offer.type
    let sides := (body type).getAppArgs
    let a := sides[1]!
    let b := sides[2]!
    let reverse := size a < size b
    let weight := min 32 (max (size a) (size b) - min (size a) (size b))
    rules := rules.push (Rule.mk id offer a b n (existing.contains k) weight reverse)
  emit "index" [("bindings",toJson offers.size),("distinct",toJson rules.size),
    ("root",toJson root.size)]
  return ⟨dir,rules,← IO.mkRef {},← IO.mkRef 0,deadline⟩

-- Only a filter. Repeated variables must bind to the same term, including Z.
-- The actual rewrite is checked by Lean in the current local context.
private partial def matchAt (p e : Expr) (env : Std.HashMap Nat Expr) :
    Option (Std.HashMap Nat Expr) := do
  match p, e with
  | .mdata _ x, y => matchAt x y env
  | x, .mdata _ y => matchAt x y env
  | .bvar i, _ =>
    if let some t := env[i]? then
      guard (t == e)
      return env
    return env.insert i e
  | .app f a, .app g b => matchAt a b (← matchAt f g env)
  | _, _ => guard (p == e); return env

private partial def sites (e : Expr) (acc : Array Expr := #[]) : Array Expr := Id.run do
  let e := e.consumeMData
  if !e.isApp then return acc
  let mut out := acc
  if e.getAppFn.isConst then out := out.push e
  for a in e.getAppArgs do out := sites a out
  return out

private structure Hit where
  rule : Rule
  score : Nat
  exact : Bool
  deriving Inhabited

private def matchRule (r : Rule) (goal : Expr) (terms : Array Expr) : Option Hit := do
  if goal.isAppOfArity ``Eq 3 then
    let a := goal.getAppArgs[1]!
    let b := goal.getAppArgs[2]!
    for (x,y) in #[(a,b),(b,a)] do
      if let some m := matchAt r.lhs x {} then
        if (matchAt r.rhs y m).isSome then return ⟨r,500,true⟩
  let p := if r.backwards then r.rhs else r.lhs
  guard p.isApp
  let n := terms.foldl (fun count t =>
    if t.getAppFn == p.getAppFn && (matchAt p t {}).isSome then count+1 else count) 0
  guard (n > 0)
  return ⟨r, r.weight * 3 + min 10 n + (if r.offer.source.helper then 0 else 5), false⟩

private def ensure (idx : Index) (r : Rule) : MetaM Unit := do
  if (← getEnv).contains r.name then return
  if r.root then throwError "missing root declaration {r.name}"
  -- An abandoned branch may have rolled back its environment. Use the same
  -- private names for the identical closed proof, and archive it only once.
  let first := !(← idx.archived.get).contains r.name
  let n ← Store.specialize idx.dir r.offer (some r.name) first
  if first then
    idx.archived.modify (·.insert n)
    let o := r.offer
    emit "installed" [("id",toJson r.id),("name",toJson n.toString),("form",toJson o.form),
      ("source",toJson o.source.idx),("origin",toJson o.source.scope),("packet",toJson o.packet),
      ("args",toJson (o.args.map (·.constName!.toString))),("type",toJson (← ppExpr o.type).pretty)]

/-- Try a checked matching equation directly, then a bounded local simp.
    No simp attributes or instance declarations escape the call. -/
def close (idx : Index) (goal : MVarId) (phase : String) (depth : Nat)
    (additional : Array Name) : MetaM Bool := goal.withContext do
  let start ← IO.monoMsNow
  if start >= idx.deadline then return false
  let q ← idx.queries.modifyGet (fun i => (i+1,i+1))
  let type ← instantiateMVars (← goal.getType)
  let terms := sites type
  let hits := idx.rules.filterMap (matchRule · type terms)
  let best := ((hits.toList.mergeSort (fun x y => x.score >= y.score)).take 6).toArray
  let fields := [("query",toJson q),("site",toJson phase),("depth",toJson depth),
    ("hits",toJson hits.size),("exact",toJson (best.any (·.exact)))]
  if best.isEmpty then
    emit "miss" (fields ++ [("ms",toJson ((← IO.monoMsNow)-start))])
    return false
  let mut rules : SimpTheorems := {}
  let mut picked := #[]
  let mut transferred := #[]
  let mut reversed := 0
  let mut status := "open"
  for hit in best do
    if (← IO.monoMsNow) >= idx.deadline then break
    let r := hit.rule
    let snap ← Meta.saveState
    try
      ensure idx r
      picked := picked.push r.name
      if !r.root then transferred := transferred.push r.name
      if hit.exact then
        let state ← Meta.saveState
        let (xs,_,eq) ← forallMetaTelescope (← getConstInfo r.name).type
        if eq.isAppOfArity ``Eq 3 then
          for rev in #[false,true] do
            let test ← Meta.saveState
            let p := mkAppN (mkConst r.name) xs
            let p ← if rev then mkEqSymm p else pure p
            if ← withReducible (isDefEq (← inferType p) type) then
              let proof ← instantiateMVars p
              if !proof.hasMVar then
                goal.assign proof
                status := "exact"
                break
            test.restore
        if status == "exact" then break
        state.restore
      rules ← rules.addConst r.name (inv := r.backwards)
      if r.backwards then reversed := reversed + 1
    catch e =>
      snap.restore
      emit "error" (fields ++ [("rule",toJson r.name.toString),
        ("error",toJson ((← e.toMessageData.toString).take 180).toString)])
  let mut changed := false
  if status == "open" then
    for n in additional do
      try rules ← rules.addConst n catch _ => pure ()
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if ← isProp d.type then
        try rules ← rules.add (.fvar d.fvarId) #[] d.toExpr catch _ => pure ()
    let ctx ← Simp.mkContext {maxSteps := 180} #[rules] (← getSimpCongrTheorems)
    try
      let (next, _) ← simpTarget goal ctx
      if let some child := next then
        changed := (← child.getType) != type
        try
          child.refl
          status := "simp"
        catch _ => pure ()
      else status := "simp"
    catch _ => status := "limited"
  let closed := status == "exact" || status == "simp"
  let used ← if closed then do
      let p ← instantiateMVars (mkMVar goal)
      pure (picked.filter p.getUsedConstants.contains)
    else pure #[]
  emit status (fields ++ [("target",toJson (← ppExpr type).pretty),
    ("picked",toJson (picked.map Name.toString)),("extra",toJson transferred.size),
    ("reversed",toJson reversed),("used",toJson (used.map Name.toString)),
    ("changed",toJson changed),("ms",toJson ((← IO.monoMsNow)-start))])
  return closed

end LeanHammerPlusPlus.AlgITP.Dynamic
