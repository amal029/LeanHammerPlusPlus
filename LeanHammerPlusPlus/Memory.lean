import LeanHammerPlusPlus.AlgITP.Persistent
import LeanHammerPlusPlus.Semantic
import LeanHammerPlusPlus.AlgITP.Tower
import LeanHammerPlusPlus.LibrarySoundness

open Lean Meta
namespace LeanHammerPlusPlus.Memory
open AlgITP
structure Record where
  folder : String
  label : String
  source : String
  origin : String
  scope : String
  form : String
  slots : Array Store.Slot := #[]
  deriving Inhabited, FromJson, ToJson

structure State where
  conditional : Array (Name × Record × Array Expr) := #[]
  ready : Array Name := #[]
  semantic : Bool := false
  imports : Array (Name × Record) := #[]
  queried : Std.HashSet UInt64 := {}
  actions : Std.HashSet String := {}
  cache : Std.HashMap Name (Array (Name × Bool)) := {}
  spent : Nat := 0
  deriving Inhabited
initialize ext : EnvExtension (Option (IO.Ref State)) ←
  registerEnvExtension (pure none) (asyncMode := .local)

def event (kind : String) (fields : List (String × Json)) : MetaM Unit := do
  logSearchEvent <| Json.mkObj [("phase",toJson "memory"),("status",toJson kind),
    ("gap",toJson ""),("detail",toJson (Json.mkObj fields).compress)]

-- Public symbols for dependent signatures. Traverse declaration dependencies
-- rather than relying on generated D0 / f0 numbering.
def indexedSymbols (seeds : Array Name) : MetaM (Array Store.Symbol) := do
  let mut todo := seeds
  let mut seen : Std.HashSet Name := {}
  let mut out := #[]
  while !todo.isEmpty && seen.size < 240 do
    let n := todo.back!
    todo := todo.pop
    if n.getRoot != `AlgITP || seen.contains n then continue
    seen := seen.insert n
    let some ci := (← getEnv).find? n | continue
    let label := String.intercalate "." ((n.toString.splitOn ".").drop 1)
    let role ← match ci with
      | .inductInfo _ => pure "type"
      | .ctorInfo _ => pure "constructor"
      | .recInfo _ => pure "recursor"
      | .thmInfo _ => pure "law"
      | _ => pure (if label.endsWith ".casesOn" || label.endsWith ".recOn" then "recursor" else "operator")
    if let .inductInfo ind := ci then
      todo := todo ++ ind.ctors.toArray ++ #[n ++ `rec,n ++ `recOn,n ++ `casesOn]
    if role == "operator" then
      try
        if let some eqs ← getEqnsFor? n then todo := todo ++ eqs
      catch _ => pure ()
    let term := mkConst n (ci.levelParams.map fun _ => .zero)
    let ty ← inferType term
    todo := todo ++ ty.getUsedConstants
    out := out.push ⟨term,Store.clean ty,label,role⟩
  return out

private def keys (g : MVarId) : MetaM (Array Name) := g.withContext do
  let mut ks := (← instantiateMVars (← g.getType)).getUsedConstants
  for d in ← getLCtx do
    if !d.isImplementationDetail then
      for k in d.type.getUsedConstants do
        if !ks.contains k then ks := ks.push k
  return ks

-- Name files are emitted once from imported public Mathlib modules.
private def math (r : IO.Ref State) (ks : Array Name) : MetaM (Array Name × Array Name) := do
  let some path ← IO.getEnv "HAMMERPP_MATH" | return (#[],#[])
  let mut lemmas := #[]
  let mut bridges := #[]
  let env ← getEnv
  for k in ks.extract 0 50 do
    if [``Eq,``Iff,``Nat,``And,``Exists,``Or].contains k || k.toString.contains "/" then continue
    let chunk ← if let some xs := (← r.get).cache[k]? then pure xs else do
      let file := System.FilePath.mk path / (k.toString ++ ".txt")
      let mut xs := #[]
      if k.toString.length < 160 && (← file.pathExists) then
        for line in (← IO.FS.readFile file).splitOn "\n" do
          let [kind,name] := line.splitOn "\t" | continue
          if !name.startsWith "AlgITP." && env.contains name.toName then xs := xs.push (name.toName,kind=="iff")
      r.modify fun x => {x with cache:=x.cache.insert k xs}
      pure xs
    for (n,b) in chunk do
      if b then
        if !bridges.contains n && bridges.size < 18 then bridges := bridges.push n
      else if !lemmas.contains n && lemmas.size < 50 then lemmas := lemmas.push n
  return (lemmas,bridges)

private def attempt (action : MetaM Unit) : MetaM Bool := do
  let p ← saveState
  try
    action
    return true
  catch _ =>
    p.restore
    return false

private partial def finish (g : MVarId) (ns : Array Name) (stop : Nat) (depth : Nat) : MetaM Unit :=
  g.withContext do
    if ← g.isAssigned then return
    if ← attempt g.assumption then return
    if ← attempt g.refl then return
    if depth == 0 then throwError "unresolved premise"
    for n in ns do
      if (← IO.monoMsNow) >= stop then break
      let saved ← saveState
      try
        let holes ← g.apply (← mkConstWithFreshMVarLevels n)
        if holes.length > 5 then throwError "fanout"
        for h in holes do finish h ns stop (depth-1)
        return
      catch ex =>
        saved.restore
        if n == `Filter.Tendsto.mul then
          event "blocked" [("lemma",toJson n.toString),("reason",toJson ((← ex.toMessageData.toString).take 400).toString)]
    throwError "no application"

-- Score the actual context after rewriting in each direction. Trying a move
-- is transactional. Conditional rewrites must discharge every side condition.
private def rewriteRanked (g : MVarId) (names : Array Name) (stop : Nat) : MetaM Bool := do
  if names.isEmpty then return false
  attempt do
    let (_,child) ← g.intros
    child.withContext do
      let t ← instantiateMVars (← child.getType)
      unless t.isAppOfArity ``Eq 3 do throwError "non-equational gap"
      let mut ranked : Array (Nat × Name × Bool × Nat) := #[]
      for n in names.extract 0 14 do
        if (← IO.monoMsNow) >= stop then break
        let ci ← getConstInfo n
        if !ci.type.getForallBody.isAppOfArity ``Eq 3 then continue
        for rev in [false,true] do
          for occ in [1,2,3] do
            if (← IO.monoMsNow) >= stop then break
            let rank ← withoutModifyingState do
              try
                let rw ← child.rewrite t (← mkConstWithFreshMVarLevels n) rev (config := {occs := .pos [occ]})
                let u ← instantiateMVars rw.eNew
                if u == t || u.hasMVar || !u.isAppOfArity ``Eq 3 then return none
                let a := u.getAppArgs[1]!
                let b := u.getAppArgs[2]!
                let score := (if a == b then 1000 else if a.getAppFn == b.getAppFn then 80 else 0) +
                  (if rw.mvarIds.isEmpty then 40 else 0) + (40 - min 40 u.approxDepth.toNat)
                return some score
              catch _ => return none
            let some score := rank | break
            ranked := ranked.push (score,n,rev,occ)
      let plans := (ranked.toList.mergeSort (fun a b => a.1 >= b.1)).take 6
      for (score,n,rev,occ) in plans do
        if (← IO.monoMsNow) >= stop then break
        let ok ← attempt do
          let rw ← child.rewrite t (← mkConstWithFreshMVarLevels n) rev (config := {occs := .pos [occ]})
          for h in rw.mvarIds do finish h names stop 1
          let h ← child.replaceTargetEq rw.eNew rw.eqProof
          finish h names stop 1
        Semantic.traceS "rewrite" [("name",toJson n.toString),("score",toJson score),("reverse",toJson rev),
          ("occurrence",toJson occ),("closed",toJson ok),("choices",toJson ranked.size)]
        if ok then return
      throwError "no closing move"

private def lookupCore (r : IO.Ref State) (g : MVarId) (site : String) (start : Nat) : MetaM Bool :=
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    if ty.hasMVar || !(← isProp ty) then return false
    let env ← getEnv
    let bank := (← r.get).imports.filter fun q => env.contains q.1
    let k := hash (ty,bank.size)
    if (← r.get).queried.contains k then return false
    r.modify fun s => {s with queried:=s.queried.insert k}
    let ks ← keys g
    let (maths,b) ← math r ks
    let imported := bank.filterMap fun (n,e) => if e.form == "algebra" then none else some n
    event "lookup" [("site",toJson site),("keys",toJson (ks.map Name.toString)),
      ("candidates",toJson (maths.map Name.toString)),("equivalences",toJson (b.map Name.toString)),
      ("inherited",toJson (imported.map Name.toString)),("residual",toJson (← ppExpr ty).pretty)]
    if imported.isEmpty && maths.isEmpty && b.isEmpty then return false
    let stop := start + (if site == "root" then 900 else 125)
    if (← r.get).semantic then
      let relevant := imported.map fun n =>
        let seen := (((env.find? n).map (·.type.getForallBody.getUsedConstants)).getD #[]).filter ks.contains
        (seen.size,n)
      let ordered := (relevant.toList.mergeSort (fun a b => a.1 >= b.1)).toArray.map Prod.snd
      if ← rewriteRanked g ordered (min stop (start + if site == "root" then 160 else 32)) then return true
    for mode in (if b.any (·.getRoot == `Represent) then [2,0,1] else [0,1,2]) do
      if (← IO.monoMsNow) >= stop then break
      if mode == 1 && imported.isEmpty || mode == 2 && b.isEmpty then continue
      let success ← attempt do
        let (_,child) ← g.intros
        let mut h := child
        if mode != 0 then
          let mut rules : SimpTheorems := {}
          for n in (if mode == 1 then imported else b) do
            try rules ← rules.addConst n catch _ => pure ()
          let ctx ← Simp.mkContext {maxSteps:=230, failIfUnchanged:=false} #[rules] (← getSimpCongrTheorems)
          let (next,_) ← h.withContext (simpAll h ctx)
          let some residual := next | return
          h := residual
        let (ms,_) ← math r (← keys h)
        if mode == 2 then
          event "converted" [("site",toJson site),("goal",toJson (← ppExpr (← h.getType)).pretty),
            ("options",toJson (ms.map Name.toString))]
        let tgt ← h.getType
        let order ← ms.mapM fun n => do
          let c ← getConstInfo n
          let mut body := c.type
          while body.isForall do body := body.bindingBody!
          let score := (if body.getAppFn == tgt.getAppFn then 50 else 0) +
            (body.getUsedConstants.filter tgt.getUsedConstants.contains).size
          return (score,n)
        let names := ((order.toList.mergeSort (fun a b => a.1 >= b.1)).map Prod.snd).toArray ++ imported
        if !(← attempt (finish h names stop 1)) then
          if mode == 2 then finish h names stop 3 else throwError "no direct proof"
      if success then
        event "solved" [("site",toJson site),("mode",toJson mode)]
        return true
    return false

def lookup (r : IO.Ref State) (g : MVarId) (site : String) : MetaM Bool := do
  if (← r.get).spent >= 3200 || (← r.get).queried.size >= 72 then return false
  let start ← IO.monoMsNow
  let snap ← saveState
  let ans ← tryCatchRuntimeEx (do
    let hb ← IO.getNumHeartbeats
    withTheReader Core.Context (fun c => {c with initHeartbeats:=hb,maxHeartbeats:=8000000}) do
      lookupCore r g site start) (fun _ => pure false)
  unless ans do snap.restore
  let ms := (← IO.monoMsNow)-start
  r.modify fun s => {s with spent:=s.spent+ms}
  return ans

def admit (r : IO.Ref State) (e : Record) (p : Expr) : MetaM Name := do
  let v ← instantiateMVars p
  if v.hasSorry || v.hasFVar || v.hasMVar then throwError "open import"
  let type ← inferType v
  checkWithKernel v
  let n ← mkAuxDeclName `lhHelperMemory
  let levels := ((Lean.collectLevelParams {} type).collect v).params.toList
  addDecl (.thmDecl {name:=n,levelParams:=levels,type,value:=v})
  archiveHelper n true
  r.modify fun s => {s with imports:=s.imports.push (n,e)}
  event "installed" [("name",toJson n.toString),("row",toJson e),
    ("statement",toJson (← ppExpr type).pretty)]
  return n

-- Expose a universally quantified conjunction as separate checked rewrite rules.
private def projections (r : IO.Ref State) (e : Record) (n : Name) : MetaM Unit := do
  let p ← mkConstWithFreshMVarLevels n
  forallTelescopeReducing (← inferType p) fun xs body => do
    unless body.isAppOfArity ``And 2 do return
    for proj in [``And.left,``And.right] do
      let value ← mkAppM proj #[mkAppN p xs]
      let _ ← admit r {e with form:="projection"} (← mkLambdaFVars xs value)

def setup (g : MVarId) : MetaM Bool := g.withContext do
  let some file ← IO.getEnv "HAMMERPP_MEMORY" | return false
  let semantic ← Semantic.enabled
  let r ← IO.mkRef ({semantic} : State)
  modifyEnv fun env => ProofGraph.lookupExt.setState (ext.setState env (some r)) (some (lookup r))
  let rows : Array Record ← IO.ofExcept (fromJson? (← IO.ofExcept (Json.parse (← IO.FS.readFile file))))
  let start ← IO.monoMsNow
  let t ← g.getType
  let ks ← keys g
  let indexed ← indexedSymbols ks
  let mut symbols ← if let some scope := Store.scopeOf t then Store.signature scope else pure indexed
  if semantic then
    -- Expose actual public non-indexed symbols when the goal uses core types.
    -- No new axioms, helper statements or concrete evaluations enter this list.
    for k in ks do
      let some ci := (← getEnv).find? k | continue
      if k.getRoot != `Bool && k.getRoot != `Nat then continue
      let mut related := #[k]
      if let .inductInfo d := ci then related := related ++ d.ctors.toArray ++ #[k ++ `rec]
      for n in related do
        if symbols.any (·.term.isConstOf n) then continue
        let some c := (← getEnv).find? n | continue
        let role := match c with
          | .inductInfo _ => "type" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"
          | .defnInfo _ => "operator" | _ => ""
        if role.isEmpty then continue
        let term := mkConst n (c.levelParams.map fun _ => .zero)
        symbols := symbols.push ⟨term,Store.clean (← inferType term),n.toString,role⟩
  for e in rows do
    if (← IO.monoMsNow) > start + 3500 then break
    try
      let base := System.FilePath.mk e.folder
      let cs ← Store.loadPacket base e.label
      Store.compatible cs
      if semantic && e.form == "interpret" then
        let k ← Store.install cs cs[0]!.name
        let cutoff := min (start+3200) ((← IO.monoMsNow)+135)
        let plans ← Semantic.search (mkConst k) e.slots symbols t e.label cutoff
        let mut installed := 0
        let mut needs := 0
        let mut known : Std.HashSet Expr := {}
        for plan in plans do
          if installed >= 3 && needs >= 2 then break
          if plan.needs.isEmpty && installed >= 3 || !plan.needs.isEmpty && needs >= 2 then continue
          let ty ← inferType plan.term
          if known.contains (Store.clean ty) then continue
          known := known.insert (Store.clean ty)
          let form := if plan.needs.isEmpty then "interpreted" else "conditional"
          let n ← admit r {e with form} plan.term
          if plan.needs.isEmpty then
            installed := installed+1
            r.modify fun st => {st with ready:=st.ready.push n}
          else
            needs := needs+1
            r.modify fun st => {st with conditional:=st.conditional.push (n,e,plan.needs)}
          Semantic.traceS form [("name",toJson n.toString),("packet",toJson e.label),
            ("source",toJson e.source),("args",toJson plan.args),("derived",toJson plan.derived),
            ("matchedExamples",toJson plan.evidence),("score",toJson plan.score),
            ("needs",toJson (← plan.needs.mapM fun l => do return (← ppExpr l).pretty))]
        continue
      let mut assignments := #[]
      if e.form == "generic" then
        let named := symbols.filter fun u => ![`Nat,`Bool].contains u.term.constName!.getRoot
        let (bs,_,_) ← Store.interpretations cs[0]!.type e.slots named (start+3300)
        for x in bs.extract 0 3 do
          unless Store.Transport.checkArgs named x.type e.slots.toList x.args.toList cs[0]!.type do
            throwError "bad interpretation"
          assignments := assignments.push x.args
      else
        assignments := #[#[]]
      if assignments.isEmpty then continue
      let k ← Store.install cs cs[0]!.name
      for args in assignments do
        let ci ← getConstInfo k
        let n ← admit r e (mkAppN (mkConst k (ci.levelParams.map Level.param)) args)
        if !args.isEmpty then event "binding" [("name",toJson n.toString),("args",toJson (args.map (·.constName!.toString)))]
        if e.form != "algebra" then projections r e n
    catch ex =>
      event "rejected" [("row",toJson e),("reason",toJson ((← ex.toMessageData.toString).take 200).toString)]
  lookup r g "root"

-- Retry a conditional specialisation only with checked terms of the
-- substituted law types. Never enqueue the conclusion as an assumption.
def pending (bank : Array Name) : MetaM (Array Name × Array InductiveCore.Proposal) := do
  let some r := ext.getState (← getEnv) | return (#[],#[])
  let st ← r.get
  if !st.semantic then return (#[],#[])
  let env ← getEnv
  let mut ready := st.ready.filter fun n => env.contains n && !bank.contains n
  let mut gaps := #[]
  let stop := (← IO.monoMsNow)+85
  for (n,e,laws) in st.conditional do
    if !env.contains n || (← IO.monoMsNow) >= stop then continue
    let key := "discharged-" ++ n.toString
    if (← r.get).actions.contains key then continue
    let mut p := mkConst n
    let mut complete := true
    for l in laws do
      let mut found := none
      for k in bank ++ ready do
        let some ci := env.find? k | continue
        if ci.levelParams.isEmpty && (Store.clean ci.type == Store.clean l ||
            (← withoutModifyingState (isDefEq ci.type l))) then
          found := some (mkConst k)
          break
      if let some v := found then p := mkApp p v
      else
        complete := false
        if gaps.size < 8 && !gaps.any (fun (q : InductiveCore.Proposal) => q.type == l) then
          gaps := gaps.push (InductiveCore.Proposal.mk l "interpretation law" 0)
          Semantic.traceS "obligation" [("packet",toJson e.label),("law",toJson (← ppExpr l).pretty)]
    if complete then
      let k ← admit r {e with form:="discharged"} p
      r.modify fun s => {s with actions:=s.actions.insert key,ready:=s.ready.push k}
      ready := ready.push k
      Semantic.traceS "discharged" [("name",toJson k.toString),("packet",toJson e.label),
        ("dependencies",toJson (p.getUsedConstants.map Name.toString))]
  return (ready,gaps)

end LeanHammerPlusPlus.Memory
