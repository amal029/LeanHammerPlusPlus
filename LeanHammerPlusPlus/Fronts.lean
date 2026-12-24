import LeanHammerPlusPlus.ProofGraph
open Lean Meta
namespace LeanHammerPlusPlus.ProofGraph.Global
abbrev Sets := List (List Nat)

def insertMin (xs : Sets) (ys : List Nat) : Sets :=
  if xs.any (fun x => x.all ys.contains) then xs
  else ys :: xs.filter (fun x => !ys.all x.contains)

structure View where
  nodes : Array Nat := #[]
  edges : Array Nat := #[]
  deriving Inhabited

/-- Backwards slice. Stop at checked facts, preserving every other alternative. -/
def slice (st : State) (goal : Nat) : View := Id.run do
  let mut todo := #[goal]
  let mut seen : Std.HashSet Nat := {}
  let mut view : View := {}
  while !todo.isEmpty do
    let i := todo.back!
    todo := todo.pop
    if seen.contains i then continue
    seen := seen.insert i
    view := {view with nodes := view.nodes.push i}
    let n := st.nodes[i]!
    if n.proof.isSome then continue
    for k in n.alternatives do
      view := {view with edges := view.edges.push k}
      todo := todo ++ st.plans[k]!.children
  return view

structure Result where
  sets : Sets
  complete : Bool
  work : Nat
  deriving Inhabited

/-- Sparse realization of the same seed, product and antichain equations as
    Planner.fronts. Cyclic edges start with empty families. A partial answer
    never licenses an inference of necessity or unreachability. -/
def saturate (st : State) (v : View) (admit : Std.HashSet Nat) (goal : Nat)
    (limit := 24000) : Result := Id.run do
  let mut tab : Std.HashMap Nat Sets := {}
  for i in v.nodes do
    if st.nodes[i]!.proof.isSome then tab := tab.insert i [[]]
    else if admit.contains i then tab := tab.insert i [[i]]
  let mut work := 0
  for _ in [:v.nodes.size+1] do
    let mut changed := false
    for k in v.edges.reverse do
      let e := st.plans[k]!
      let old := tab.getD e.parent []
      work := work+1
      if work > limit then return ⟨tab.getD goal [],false,work⟩
      if old == [[]] || e.children.any (fun i => (tab.getD i []).isEmpty) then continue
      let mut acc : Sets := [[]]
      for i in e.children do
        let mut tmp : Sets := []
        for a in acc do
          for b in tab.getD i [] do
            work := work+1
            if work > limit || tmp.length >= 256 then return ⟨tab.getD goal [],false,work⟩
            tmp := insertMin tmp ((a ++ b).eraseDups.mergeSort)
        acc := tmp
      let ys := acc.foldl insertMin old
      if ys != old then
        if ys.length > 256 then return ⟨tab.getD goal [],false,work⟩
        tab := tab.insert e.parent ys
        changed := true
    if !changed then break
  return ⟨tab.getD goal [],true,work⟩

/-- For small slices compute directly with the proved Lean definitions too. -/
def reference (st : State) (v : View) (admit : Std.HashSet Nat) (goal : Nat) : Sets := Id.run do
  let ids := v.nodes
  let idx := fun i => (ids.findIdx? (· == i)).bind fun j => if h : j < ids.size then some (⟨j,h⟩ : Fin ids.size) else none
  let some g := idx goal | return []
  let facts : Planner.Mask ids.size := ⟨fun i => st.nodes[ids[i]]!.proof.isSome⟩
  let choices : Planner.Mask ids.size := ⟨fun i => admit.contains ids[i]⟩
  let mut rules : Planner.Graph ids.size := []
  for k in v.edges do
    let e := st.plans[k]!
    let some p := idx e.parent | continue
    rules := ⟨p,e.children.toList.filterMap idx⟩ :: rules
  return (Planner.needs rules facts choices g).map fun m => (m.toList.map (fun i => ids[i])).mergeSort

def increment (ss : Sets) (batch : List Nat) : Sets :=
  let ids := ss.flatten.eraseDups.toArray
  let mask (xs : List Nat) : Planner.Mask ids.size := ⟨fun i => xs.contains ids[i]⟩
  (Planner.update (ss.map mask) (mask batch)).map fun m => (m.toList.map (fun i => ids[i])).mergeSort

def required (ss : Sets) : List Nat :=
  (ss.headD []).filter fun i => ss.all (·.contains i)

def equivalent (a b : Expr) : MetaM Bool := withoutModifyingState do
  if a == b then return true
  withLCtx {} #[] do
    if ← isDefEq a b then return true
    -- Compare closed propositions up to a permutation of independent binders.
    forallTelescope a fun xs t => forallTelescope b fun ys u => do
      if xs.size != ys.size || xs.size > 12 then return false
      let mut used : Array Expr := #[]
      let mut rest := xs
      for i in [:ys.size] do
        let ty := (← inferType ys[i]!).replaceFVars (ys.extract 0 i) used
        let mut hit : Option Expr := none
        for x in rest do
          if ← isDefEq (← inferType x) ty then
            hit := some x
            break
        let some x := hit | return false
        rest := rest.erase x
        used := used.push x
      let u := u.replaceFVars ys used
      if ← isDefEq t u then return true
      if t.isAppOfArity ``Eq 3 && u.isAppOfArity ``Eq 3 then
        return (← isDefEq t.appArg! u.appFn!.appArg!) && (← isDefEq t.appFn!.appArg! u.appArg!)
      return false

def analyze (s : Store) (goal : Nat) (anc : List Nat) (site : String) : MetaM Result := do
  let start ← IO.monoMsNow
  let st ← s.state.get
  let v := slice st goal
  let c ← s.control.get
  let mut banned := c.banned
  let mut compared := c.compared
  let mut admit : Std.HashSet Nat := {}
  let mut omitted := #[]
  for i in v.nodes do
    if st.nodes[i]!.proof.isSome || !c.offered.contains i || anc.contains i || i == goal then continue
    if !compared.contains i then
      compared := compared.insert i
      let same ← try equivalent st.nodes[0]!.type st.nodes[i]!.type catch _ => pure false
      if same then
        banned := banned.insert i
        s.log "equivalent" [("id",toJson i),("parent",toJson (0:Nat))]
    let same ← if goal == 0 || banned.contains i then pure false else
      try equivalent st.nodes[goal]!.type st.nodes[i]!.type catch _ => pure false
    if same || banned.contains i then omitted := omitted.push i
    else admit := admit.insert i
  let mut mode := "sparse"
  let mut answer : Option Result := none
  if goal == 0 && anc.isEmpty then
    if let some (edges,count,nban,serial,xs) := c.cached then
      if edges == st.plans.size && count == c.offered.size && nban == banned.size then
        if serial == st.serial then
          mode := "cache"
          answer := some ⟨xs,true,0⟩
        else if xs.length <= 24 && c.pending.all c.offered.contains then
          mode := "incremental"
          answer := some ⟨increment xs c.pending,true,0⟩
  let mut r := answer.getD {sets:=[],complete:=false,work:=0}
  if answer.isNone then
    r := saturate st v admit goal
    -- Full reference evaluation belongs in the offline audit. Exact sparse
    -- saturation already records whether the work limit truncated a frontier.
    if v.nodes.size <= 3 && v.edges.size <= 3 then
      let exact := reference st v admit goal
      if !r.complete || !(exact.all r.sets.contains && r.sets.all exact.contains) then
        s.log "referenceMismatch" [("goal",toJson goal)]
      r := {r with sets := exact, complete := true}
      mode := "needs"
  let ids := r.sets.flatten.eraseDups
  let must := if r.complete then required r.sets else []
  let score := fun (i : Nat) =>
    let shared := (r.sets.filter (·.contains i)).length
    let width := (r.sets.filter (·.contains i)).foldl (fun m a => min m a.length) 1000
    let useCount := st.nodes[i]!.parents.size
    (((if must.contains i then 0 else 1) * 1001 + (1000-shared)) * 1001 + width) * 10001 + (10000-useCount)
  -- Keep mandatory nodes first. Among alternatives, prefer a checked
  -- specialization that removes object parameters, then the graph score.
  let precedes := fun (i j : Nat) =>
    let a := c.structural.getD i 0
    let b := c.structural.getD j 0
    if must.contains i != must.contains j then must.contains i
    else if a != b then a > b
    else score i < score j || (score i == score j && i ≤ j)
  let ranking := (ids.mergeSort precedes).toArray
  let mut next := {c with compared,banned,samples:=c.samples+1}
  if goal == 0 && anc.isEmpty then
    let cache := if r.complete then some (st.plans.size,c.offered.size,banned.size,st.serial,r.sets) else none
    next := {next with cached:=cache, ranking, pending:=[]}
  s.control.set next
  s.log "frontier" [("goal",toJson goal),("site",toJson site),("exclude",toJson anc),
    ("nodes",toJson v.nodes.size),("edges",toJson v.edges.size),("mode",toJson mode),
    ("omitted",toJson omitted),("complete",toJson r.complete),("work",toJson r.work),
    ("sets",toJson r.sets),("mandatory",toJson must),("ranked",toJson ranking),
    ("elapsed",toJson ((← IO.monoMsNow)-start))]
  return r
end LeanHammerPlusPlus.ProofGraph.Global
