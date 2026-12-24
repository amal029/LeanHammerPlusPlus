import LeanHammerPlusPlus.Bridge

open Lean Meta

namespace LeanHammerPlusPlus.InductiveCore

/-- A generalized obligation and the proof-search rule that proposed it. -/
structure Proposal where
  type : Expr
  origin : String
  priority : Nat

private partial def subterms (term : Expr) (acc : Array Expr := #[]) : Array Expr :=
  if acc.size >= 150 || acc.contains term then acc
  else
    let acc := if term.hasLooseBVars || term.hasMVar then acc else acc.push term
    match term with
    | .app f x => subterms x (subterms f acc)
    | .forallE _ type body _ | .lam _ type body _ => subterms body (subterms type acc)
    | .mdata _ term | .proj _ _ term => subterms term acc
    | _ => acc

private def equality? (term : Expr) : Option (Expr × Expr) := do
  let #[_, left, right] := term.getAppArgs | none
  if term.isAppOf ``Eq then some (left, right) else none

def offer (left right : Expr) (origin : String) (priority : Nat)
    (support : Array Expr := #[]) : MetaM (Option Proposal) :=
  withoutModifyingState do
    try
      let leftType ← inferType left
      unless ← isDefEq leftType (← inferType right) do return none
      if ← isDefEq left right then return none
      let schema ← abstractGap (← mkEq left right) support
      return some ⟨schema.type, origin, priority⟩
    catch _ => return none

private def replaceTerm (expr sub replacement : Expr) : Expr :=
  expr.replace fun e => if e == sub then some replacement else none

private def abstractPair (left right term : Expr) (origin : String) (priority : Nat) :
    MetaM (Option Proposal) := do
  let ty ← inferType term
  withLocalDeclD `abstracted ty fun x =>
    offer (replaceTerm left term x) (replaceTerm right term x) origin priority

private def contextFree (e : Expr) : Bool :=
  e.getAppArgs.all fun x => x.isFVar || x.isSort || x.isConst

private partial def sites (e : Expr) (path : List Bool := []) : List (List Bool × Expr) :=
  (path.reverse, e) :: match e with
  | .app f a => sites f (false :: path) ++ sites a (true :: path)
  | _ => []

private def atSite (e : Expr) (path : List Bool) (value : Expr) : Expr :=
  match path, e with
  | [], _ => value
  | true :: rest, .app f a => mkApp f (atSite a rest value)
  | false :: rest, .app f a => mkApp (atSite f rest value) a
  | _, _ => e

private def sameType (left right : Expr) : MetaM Bool :=
  withoutModifyingState (isDefEq left right)

def nullaryConstructors (type : Expr) : MetaM (Array Expr) := do
  let ty ← whnf type
  let .const name levels := ty.getAppFn | return #[]
  let some (.inductInfo info) := (← getEnv).find? name | return #[]
  let params := ty.getAppArgs.extract 0 info.numParams
  let mut values := #[]
  for ctor in info.ctors do
    let value := mkAppN (mkConst ctor levels) params
    if ← sameType (← inferType value) ty then values := values.push value
  return values

private def unaryConstructors (type : Expr) : MetaM (Array Expr) := do
  let type ← whnf type
  let .const name levels := type.getAppFn | return #[]
  let some (.inductInfo info) := (← getEnv).find? name | return #[]
  let params := type.getAppArgs.extract 0 info.numParams
  let mut constructors := #[]
  for ctor in info.ctors do
    let constructor := mkAppN (mkConst ctor levels) params
    let .forallE _ input output _ ← whnf (← inferType constructor) | continue
    if !output.hasLooseBVars && (← sameType input type) && (← sameType output type) then
      constructors := constructors.push constructor
  return constructors

structure Operation where
  term : Expr
  inputs : Array Expr
  output : Expr

/-- Recover the typed operation spine from an application in the theorem or a defining equation. -/
private def operation? (term : Expr) : MetaM (Option Operation) := do
  let .const name _ := term.getAppFn | return none
  let some (.defnInfo _) := (← getEnv).find? name | return none
  let some _ ← getEqnsFor? name | return none
  let mut op := term.getAppFn
  for arg in term.getAppArgs do
    let .forallE _ domain _ binder ← whnf (← inferType op) | break
    if binder.isExplicit && !(← whnf domain).isSort then break
    op := mkApp op arg
  let mut arity := #[]
  let mut type ← inferType op
  for _ in [:3] do
    let .forallE _ domain result binder ← whnf type | break
    unless binder.isExplicit && !result.hasLooseBVars do return none
    arity := arity.push domain
    type := result
  if arity.isEmpty || (← whnf type).isForall || (← isProp type) then return none
  return some ⟨op, arity, type⟩

def operations (goal : Expr) : MetaM (Array Operation) := do
  let mut out : Array Operation := #[]
  for term in subterms goal do
    if out.size >= 12 then break
    if let some op ← operation? term then
      unless out.any (·.term == op.term) do out := out.push op
  return out

private def emit (out : Array Proposal) (left right : Expr) (origin : String) (priority : Nat) :
    MetaM (Array Proposal) := do
  let some p ← offer left right origin priority | return out
  return out.push p

private def schemas (op : Operation) (others : Array Operation) : MetaM (Array Proposal) := do
  match op.inputs with
  | #[type] =>
    unless ← sameType op.output type do return #[]
    withLocalDeclD `x type fun x =>
      emit #[] (mkApp op.term (mkApp op.term x)) x "involution schema" 4
  | #[leftType, rightType] =>
    withLocalDeclD `x leftType fun x => withLocalDeclD `y rightType fun y => do
      let f := mkApp2 op.term
      let leftHom ← sameType leftType op.output
      let rightHom ← sameType rightType op.output
      let mut out := #[]
      for c in ← nullaryConstructors leftType do
        if rightHom then out ← emit out (f c y) y "left unit schema" 2
        if leftHom then out ← emit out (f c y) c "left boundary schema" 5
      for c in ← nullaryConstructors rightType do
        if leftHom then out ← emit out (f x c) x "right unit schema" 2
        if rightHom then out ← emit out (f x c) c "right boundary schema" 5
      -- A repeated endomorphism action in the input can commute even if its
      -- two arguments have different types. Test the interchange law before
      -- considering specializations at individual constructor values.
      if rightHom && !leftHom then
        out ← withLocalDeclD `z leftType fun z =>
          emit out (f x (f z y)) (f z (f x y)) "nested action abstraction" 6
      if leftHom && !rightHom then
        out ← withLocalDeclD `z rightType fun z =>
          emit out (f (f x y) z) (f (f x z) y) "nested action abstraction" 6
      if leftHom && rightHom then
        out ← emit out (f x y) (f y x) "commutativity schema" 5
        out ← withLocalDeclD `z op.output fun z =>
          emit out (f (f x y) z) (f x (f y z)) "associativity schema" 3
      for outer in ← unaryConstructors op.output do
        for inner in ← unaryConstructors leftType do
          out ← emit out (f (mkApp inner x) y) (mkApp outer (f x y)) "left constructor transport" 3
        for inner in ← unaryConstructors rightType do
          out ← emit out (f x (mkApp inner y)) (mkApp outer (f x y)) "right constructor transport" 3
      for observer in others do
        let #[input] := observer.inputs | continue
        unless ← sameType input op.output do continue
        if leftHom && rightHom then
          for combine in others do
            let #[a, b] := combine.inputs | continue
            if (← sameType a observer.output) && (← sameType b observer.output) &&
                (← sameType combine.output observer.output) then
              let u := mkApp observer.term
              out ← emit out (u (f x y)) (mkApp2 combine.term (u x) (u y)) "observer composition" 5
              out ← emit out (u (f x y)) (mkApp2 combine.term (u y) (u x)) "reversed observer composition" 6
      return out
  | _ => return #[]

private def strengthen (left right : Expr) (ops : Array Operation) : MetaM (Array Proposal) := do
  let rightType ← inferType right
  let mut out := #[]
  for (path, term) in (sites left).drop 1 |>.take 32 do
    if term.isFVar || !contextFree term then continue
    let .const name _ := term.getAppFn | continue
    unless (← getEnv).find? name |>.any (fun c => match c with
      | .ctorInfo _ => true
      | _ => false) do continue
    let type ← inferType term
    if (← whnf type).isForall then continue
    out ← withLocalDeclD `accumulator type fun acc => do
      let lhs := atSite left path acc
      let mut candidates := out
      for op in ops do
        let #[a, b] := op.inputs | continue
        unless ← sameType op.output rightType do continue
        if (← sameType a rightType) && (← sameType b type) then
          candidates ← emit candidates lhs (mkApp2 op.term right acc) "accumulator strengthening" 1
        if (← sameType a type) && (← sameType b rightType) then
          candidates ← emit candidates lhs (mkApp2 op.term acc right) "accumulator strengthening" 2
      return candidates
  return out

private partial def withArguments (types : List Expr) (args : Array Expr)
    (action : Array Expr → MetaM (Array Proposal)) : MetaM (Array Proposal) :=
  match types with
  | [] => action args
  | type :: rest => withLocalDeclD (Name.mkSimple s!"x{args.size}") type fun arg =>
    withArguments rest (args.push arg) action

private def matchingOperations (ops : Array Operation) (inputs : Array Expr) (output : Expr) :
    MetaM (Array Operation) := ops.filterM fun op => do
  if op.inputs.size != inputs.size || !(← sameType op.output output) then return false
  for (actual, expected) in op.inputs.zip inputs do
    unless ← sameType actual expected do return false
  return true

private def constructorContexts (op : Operation) (other : Operation) (x y : Expr)
    (ops : Array Operation) (start : Array Proposal) : MetaM (Array Proposal) := do
  unless ← sameType op.inputs[0]! op.output do return start
  unless ← sameType op.inputs[1]! op.output do return start
  let type ← whnf op.output
  let .const name levels := type.getAppFn | return start
  let some (.inductInfo info) := (← getEnv).find? name | return start
  let mut out := start
  for ctor in info.ctors do
    let head := mkAppN (mkConst ctor levels) (type.getAppArgs.extract 0 info.numParams)
    let alternatives ← forallTelescopeReducing (← inferType head) fun fields result => do
      if fields.size > 3 || !(← sameType result type) then return #[]
      let mut alternatives := #[]
      for i in [:fields.size] do
        if ← sameType (← inferType fields[i]!) type then
          let ctorWithY := mkAppN head (fields.set! i y)
          let observed := mkApp other.term (mkApp2 op.term x y)
          for wrapper in ← unaryConstructors other.output do
            alternatives ← emit alternatives (mkApp other.term (mkApp2 op.term x ctorWithY))
              (mkApp wrapper observed) "constructor observation transport" 6
          if ← sameType type other.output then
            for zero in ← nullaryConstructors type do
              let closed := mkAppN head (fields.set! i zero)
              let destination := mkAppN head (fields.set! i (mkApp other.term x))
              alternatives ← emit alternatives (mkApp other.term (mkApp2 op.term x closed)) destination
                "constructor extension" 6
      return alternatives
    out := out ++ alternatives
  for next in ← matchingOperations ops #[other.output, type] type do
    out ← emit out (mkApp2 next.term (mkApp other.term x) (mkApp2 op.term x y))
      (mkApp2 op.term y x) "observer context" 7
  return out

private def theorySchemas (op : Operation) (ops : Array Operation) : MetaM (Array Proposal) := do
  let mut out := #[]
  for other in ← matchingOperations ops op.inputs op.output do
    if other.term != op.term then
      out := out ++ (← withArguments op.inputs.toList #[] fun args =>
        emit #[] (mkAppN op.term args) (mkAppN other.term args) "operation equivalence" 7)
  let #[left, right] := op.inputs | return out
  return ← withLocalDeclD `x left fun x => withLocalDeclD `y right fun y => do
    let f := mkApp2 op.term
    let mut result := out
    for observer in ops do
      if observer.inputs.size != 1 then continue
      if (← sameType observer.inputs[0]! op.output) && (← sameType right op.output) then
        for combine in ← matchingOperations ops #[left, observer.output] observer.output do
          result ← emit result (mkApp observer.term (f x y))
            (mkApp2 combine.term x (mkApp observer.term y)) "mixed composition" 5
        result ← constructorContexts op observer x y ops result
      if (← sameType observer.inputs[0]! left) && (← sameType observer.output op.output) &&
          (← sameType right op.output) then
        for combine in ← matchingOperations ops #[right, right] right do
          if combine.term == op.term && (← sameType left right) then continue
          let observed := mkApp observer.term x
          result ← emit result (f x y) (mkApp2 combine.term observed y) "accumulator decomposition" 5
          result ← emit result (f x y) (mkApp2 combine.term y observed) "reversed accumulator decomposition" 5
    if (← sameType left op.output) && (← sameType right op.output) then
      result ← withLocalDeclD `z op.output fun z => do
        let mut result := result
        for combine in ← matchingOperations ops #[left, right] op.output do
          if combine.term == op.term then continue
          let g := mkApp2 combine.term
          result ← emit result (f (g x y) z) (g (f x z) (f y z)) "right distribution" 7
          result ← emit result (f z (g x y)) (g (f z x) (f z y)) "left distribution" 7
        return result
    return result

def rootProposals (goal : MVarId) : MetaM (Array Proposal) := goal.withContext do
  let target ← whnf (← goal.getType)
  let some (left, right) := equality? target | return #[]
  let ops ← operations target
  let mut out := (← strengthen left right ops) ++ (← strengthen right left ops)
  for op in ops do
    out := out ++ (← schemas op ops)
  return out

def signatureOperation? (name : Name) : MetaM (Option Operation) :=
  withoutModifyingState do
    let mut head ← mkConstWithFreshMVarLevels name
    for _ in [:4] do
      let .forallE _ domain _ _ ← whnf (← inferType head) | break
      unless (← whnf domain).isSort do break
      let mut actual := none
      for decl in ← localDeclarations do
        if (← whnf decl.type).isSort && (← sameType decl.type domain) then
          actual := some decl.toExpr
          break
      let some arg := actual | return none
      head := mkApp head arg
    operation? (← instantiateMVars head)

/-- Seed the native-style typed templates from the input vocabulary, including operations
    appearing in defining equations reached from the goal. -/
def theoryProposals (goal : MVarId) (equations : Array Name) : MetaM (Array Proposal) := goal.withContext do
  let target ← whnf (← goal.getType)
  let some (left, right) := equality? target | return #[]
  let mut ops ← operations target
  for equation in equations do
    let some info := (← getEnv).find? equation | continue
    let type := info.type
    for name in type.getUsedConstants do
      if ops.size >= 18 then break
      unless ops.any (fun op => op.term.getAppFn.constName? == some name) do
        if let some op ← signatureOperation? name then ops := ops.push op
  let mut out := (← strengthen left right ops) ++ (← strengthen right left ops)
  for op in ops do
    out := out ++ (← schemas op ops) ++ (← theorySchemas op ops)
  return out

/-- Generate lemmas from terms reached by branch equality search, before the local context is restored. -/
def frontierProposals (goal : MVarId) (pairs : Array (Expr × Expr)) : MetaM (Array Proposal) :=
  goal.withContext do
    let mut out := #[]
    for (left, right) in pairs.extract 0 16 do
      out ← emit out left right "reachable branch equality" 7
      let shared := (subterms left).filter (subterms right).contains
      let ls := (sites left).toArray
      let rs := (sites right).toArray
      for term in shared.extract 0 20 do
        if term == left || term == right || !(term.isApp || term.isFVar || term.isConst) then continue
        let type ← whnf (← inferType term)
        if type.isForall || type.isSort || (← isProp type) then continue
        let a := (ls.filter (fun p => p.2 == term)).map (·.1)
        let b := (rs.filter (fun p => p.2 == term)).map (·.1)
        if a.isEmpty || b.isEmpty then continue
        if term.isFVar && a.size == 1 && b.size == 1 then continue
        let paths := if a.size + b.size > 2 then #[(a[0]!,b[0]!), (a.back!,b.back!)]
          else #[(a[0]!,b[0]!)]
        for (i,j) in paths do
          let candidate ← withLocalDeclD `independent type fun v =>
            offer (atSite left i v) (atSite right j v) "selective abstraction" 8
          if let some p := candidate then out := out.push p
        if term.isApp && a.size + b.size > 2 then
          if let some p ← abstractPair left right term "reachable subterm abstraction" 8 then
            out := out.push p
      if out.size >= 30 then break
    return out

/-- Abstract a repeated application, including occurrences on just one side
    after rewriting the other side backwards through a local hypothesis. -/
def liftedResiduals (goal : MVarId) : MetaM (Array Proposal) := goal.withContext do
  let some (l, r) := equality? (← whnf (← goal.getType)) | return #[]
  let mut out := #[]
  let mut pairs := #[(l,r)]
  for d in ← localDeclarations do
    let some (a,b) := equality? d.type | continue
    for (fromExpr,toExpr) in [(a,b),(b,a)] do
      if !toExpr.isApp then continue
      let l' := replaceTerm l fromExpr toExpr
      let r' := replaceTerm r fromExpr toExpr
      if l' != l then pairs := pairs.push (l',r)
      if r' != r then pairs := pairs.push (l,r')
  for (a,b) in pairs.extract 0 8 do
    let right := subterms b
    for term in subterms a do
      if !term.isApp || term == a || term == b || !right.contains term then continue
      let type ← whnf (← inferType term)
      if type.isSort || type.isForall || (← isProp type) then continue
      try
        if let some p ← abstractPair a b term "lifted induction abstraction" 5 then
          unless p.type.hasMVar || p.type.hasFVar do
            check p.type
            out := out.push p
      catch _ => pure ()
      if out.size >= 6 then return out
  return out

/-- Generalize open equations immediately, while their branch locals are still in scope. -/
def branchProposals (goal : MVarId) : MetaM (Array Proposal) := goal.withContext do
  let target ← whnf (← goal.getType)
  let some (left, right) := equality? target | return #[]
  let ctx ← simpContextFor target
  let (l, _) ← simp left ctx
  let (r, _) ← simp right ctx
  let left := l.expr
  let right := r.expr
  let mut out ← emit #[] left right "normalized branch residual" 7
  let shared := (subterms left).filter (subterms right).contains
  for term in shared.extract 0 36 do
    if term == left || term == right || !term.isApp then continue
    let type ← whnf (← inferType term)
    if type.isForall || type.isSort || (← isProp type) then continue
    if let some p ← abstractPair left right term "shared subterm abstraction" 4 then
      out := out.push p
    if out.size >= 8 then break
  let supporting ← (← localDeclarations).filterM fun d => do
    forallTelescopeReducing d.type fun _ body =>
      return body.isAppOfArity ``Eq 3 &&
        (subterms left ++ subterms right).any fun term =>
          term.isFVar && d.type.containsFVar term.fvarId!
  if !supporting.isEmpty then
    if let some p ← offer left right "conditional branch residual" 9 (supporting.extract 0 3 |>.map (·.toExpr)) then
      out := out.push p
  return out

private def occurrenceScore (target : Expr) (decl : LocalDecl) : Nat :=
  (subterms target).foldl (fun n term => n + if term.getAppArgs.contains decl.toExpr then 1 else 0) 0

def inductionChoices (goal : MVarId) : MetaM (Array (LocalDecl × Bool)) := goal.withContext do
  let target ← whnf (← goal.getType)
  let targetType := if target.isAppOfArity ``Eq 3 then target.getAppArgs[0]!.getAppFn.constName? else none
  let mut choices := #[]
  for decl in ← localDeclarations do
    if decl.value?.isSome || !target.containsFVar decl.fvarId then continue
    let some name := (← whnf decl.type).getAppFn.constName? | continue
    let some (.inductInfo info) := (← getEnv).find? name | continue
    if info.isRec || info.numCtors > 1 then
      let score := min 12 (occurrenceScore target decl) +
        (if info.numIndices > 0 then 20 else 0) +
        (if targetType == some name && info.numIndices > 0 then 24 else 0)
      choices := choices.push (decl, info.isRec, score)
  return (choices.qsort fun a b => a.2.2 > b.2.2).map fun (d, recursive, _) => (d, recursive)

def split (goal : MVarId) (major : LocalDecl) (induction generalize : Bool) : MetaM (List MVarId) :=
  goal.withContext do
    let majorType ← whnf major.type
    let some name := majorType.getAppFn.constName? | throwError "unsupported eliminator"
    if !induction then
      return (← goal.cases major.fvarId).toList.map (·.mvarId)
    let pending ← if generalize then do
      let target ← goal.getType
      let mut general := #[]
      for d in ← localDeclarations do
        if d.fvarId == major.fvarId || d.value?.isSome || !target.containsFVar d.fvarId ||
            majorType.containsFVar d.fvarId || (← isProp d.type) || (← whnf d.type).isSort then
          continue
        general := general.push d.fvarId
      if general.isEmpty then throwError "no parameters to generalize"
      (·.2) <$> goal.revert general
    else pure goal
    return (← pending.induction major.fvarId (name ++ `rec)).toList.map (·.mvarId)

private structure RewriteRule where
  proof : Expr
  reverse : Bool

private def ruleDirections (proof : Expr) : MetaM (Array RewriteRule) := do
  forallTelescopeReducing (← inferType proof) fun binders body => do
    let some (left, right) := equality? body | return #[]
    return (if binders.contains left.getAppFn then #[] else #[⟨proof, false⟩]) ++
      (if binders.contains right.getAppFn then #[] else #[⟨proof, true⟩])

private def rewriteRules (target : Expr) (bank : Array Name) : MetaM (Array RewriteRule) := do
  let mut rules := #[]
  for decl in ← localDeclarations do
    if ← isProp decl.type then rules := rules ++ (← ruleDirections decl.toExpr)
  let mut names := bank
  for name in ← studyDefinitions #[target] do
    if let some equations ← getEqnsFor? name then names := names ++ equations
  for name in names.extract 0 28 do
    rules := rules ++ (← ruleDirections (← mkConstWithFreshMVarLevels name))
  return rules

private def rewriteStep (g : MVarId) (term : Expr) (rule : RewriteRule) :
    MetaM (Option (Expr × Expr)) := withoutModifyingState do
  try
    let edge ← g.rewrite term rule.proof rule.reverse
    let value ← instantiateMVars edge.eNew
    let proof ← instantiateMVars edge.eqProof
    if value == term || value.hasMVar || proof.hasMVar || !edge.mvarIds.isEmpty then
      return none
    return some (value, proof)
  catch _ => return none

private structure Frontier where
  reached : Std.HashMap Expr Expr
  pending : Array Expr

private def Frontier.root (term : Expr) : MetaM Frontier := do
  return ⟨({} : Std.HashMap Expr Expr).insert term (← mkEqRefl term), #[term]⟩

private def expand (g : MVarId) (front : Frontier) (rules : Array RewriteRule) (cap : Nat) :
    MetaM Frontier := do
  let mut reached := front.reached
  let mut pending := #[]
  for term in front.pending do
    for rule in rules do
      if reached.size >= cap then return ⟨reached, pending⟩
      let some (next, proof) ← rewriteStep g term rule | continue
      if reached.contains next || (subterms next).size >= 110 then continue
      reached := reached.insert next (← mkEqTrans reached[term]! proof)
      pending := pending.push next
  return ⟨reached, pending⟩

/-- Explore both endpoints with checked rewrite edges, then compose a path through a shared term. -/
def rewriteClosure (goal : MVarId) (bank : Array Name) (cap : Nat) : MetaM Unit :=
  goal.withContext do
    let target ← whnf (← goal.getType)
    let some (left, right) := equality? target | throwError "rewrite closure expects equality"
    let rules ← rewriteRules target bank
    let mut fromLeft ← Frontier.root left
    let mut fromRight ← Frontier.root right
    for _ in [:2] do
      fromLeft ← expand goal fromLeft rules cap
      fromRight ← expand goal fromRight rules cap
      for (term, proof) in fromLeft.reached do
        if let some other := fromRight.reached[term]? then
          goal.assign (← mkEqTrans proof (← mkEqSymm other))
          return
    throwError "no equality path within the rewrite limit"

partial def sample (type : Expr) (seed depth : Nat) : MetaM (Option Expr) := do
  let type ← whnf type
  if type == mkSort (.succ .zero) then
    return some (mkConst (if seed % 2 == 0 then ``Nat else ``Bool))
  if type.isConstOf ``Nat then return some (mkNatLit (seed % 4))
  let .const name levels := type.getAppFn | return none
  let some (.inductInfo info) := (← getEnv).find? name | return none
  if info.ctors.isEmpty || info.numIndices > 0 then return none
  let constructors := info.ctors.toArray
  let params := type.getAppArgs.extract 0 info.numParams
  for i in [:constructors.size] do
    let ctor := constructors[(seed + i) % constructors.size]!
    let initial := mkAppN (mkConst ctor levels) params
    if ← sameType (← inferType initial) type then return some initial
    if depth == 0 then continue
    let mut term := initial
    for field in [:4] do
      let .forallE _ domain _ _ ← whnf (← inferType term) | break
      let some value ← sample domain (seed / (field + 1) + field) (depth - 1) | break
      term := mkApp term value
    if ← sameType (← inferType term) type then return some term
  return none

partial def constructorConflict (left right : Expr) (fuel : Nat) : MetaM Bool := do
  if fuel == 0 then return false
  let type ← inferType left
  if (← isProp type) || !(← sameType type (← inferType right)) then return false
  let left ← whnf left
  let right ← whnf right
  if let .lit (.natVal a) := left then
    if let .lit (.natVal b) := right then return a != b
  let some a := left.getAppFn.constName? | return false
  let some b := right.getAppFn.constName? | return false
  let env ← getEnv
  let some (.ctorInfo ac) := env.find? a | return false
  let some (.ctorInfo bc) := env.find? b | return false
  if ac.induct != bc.induct then return false
  if a != b then return true
  let xs := left.getAppArgs
  let ys := right.getAppArgs
  for i in [ac.numParams:min xs.size ys.size] do
    if ← constructorConflict xs[i]! ys[i]! (fuel - 1) then return true
  return false

/-- Discard candidates only when a closed sample computes to distinct constructors. -/
def sampledConflict (type : Expr) : MetaM Bool := withoutModifyingState do
  for trial in [:8] do
    let mut body := type
    for i in [:8] do
      let .forallE _ domain rest _ ← whnf body | break
      let some arg ← sample domain (trial * (i + 1) + i * i) 2 | break
      body := rest.instantiate1 arg
    if let some (left, right) := equality? (← whnf body) then
      if ← constructorConflict left right 8 then return true
  return false

end LeanHammerPlusPlus.InductiveCore
