import LeanHammerPlusPlus.AlgITP.Tower
import LeanHammerPlusPlus.Bridge

open Lean Meta

namespace LeanHammerPlusPlus.AlgITP

structure CheckedAlgebraLemma where
  statement : Expr
  proof : Expr
  arguments : Array Expr
  origin : String

private def pack (origin : String) (statement proof : Expr) : MetaM CheckedAlgebraLemma := do
  let declarations ← localDeclarations
  let support := declarations.filter (fun d => proof.containsFVar d.fvarId)
  let schema ← abstractGap statement (support.map (·.toExpr))
  let value ← mkLambdaFVars schema.arguments proof
  return ⟨schema.type, value, schema.arguments, origin⟩

private def binary? (term : Expr) : Option (Expr × Expr × Expr) := do
  let #[left, right] := term.getAppArgs | none
  return (term.getAppFn, left, right)

private def equals? (term : Expr) : Option (Expr × Expr) := do
  let #[_, lhs, rhs] := term.getAppArgs | none
  if term.isAppOf ``Eq then some (lhs, rhs) else none

private inductive Kind where
  | associative (op : Expr)
  | identity (op unit : Expr) (left : Bool)
  | inverse (op unit inv : Expr) (left : Bool)
  deriving Inhabited

private def detect (type : Expr) : MetaM (Option Kind) :=
  forallTelescopeReducing type fun binders body => do
    let some (lhs, rhs) := equals? body | return none
    let some (op, a, b) := binary? lhs | return none
    if let #[x, y, z] := binders then
      if binary? a == some (op, x, y) && b == z && binary? rhs == some (op, x, mkApp2 op y z) then
        return some (.associative op)
    let #[x] := binders | return none
    if rhs == x then
      if b == x && !a.containsFVar x.fvarId! then return some (.identity op a true)
      if a == x && !b.containsFVar x.fvarId! then return some (.identity op b false)
    else if !rhs.containsFVar x.fvarId! then
      if a == x && b.getAppArgs == #[x] then return some (.inverse op rhs b.getAppFn false)
      if b == x && a.getAppArgs == #[x] then return some (.inverse op rhs a.getAppFn true)
    return none

private structure InverseLaws where
  op : Expr
  unit : Expr
  inverse : Expr
  assoc : Expr
  leftIdentity : Expr
  rightIdentity : Expr
  leftInverse : Expr
  rightInverse : Expr

private def fromGroup (p : Tower.Profile) (op unit inv : Expr) : MetaM InverseLaws := do
  unless Tower.has p `group #[op,unit,inv] do throwError "no group at this operation"
  return ⟨op,unit,inv, ← Tower.evidence p `assoc #[op],
    ← Tower.evidence p `idL #[op,unit], ← Tower.evidence p `idR #[op,unit],
    ← Tower.evidence p `invL #[op,unit,inv], ← Tower.evidence p `invR #[op,unit,inv]⟩

private def liftLeft (op fixed proof : Expr) : MetaM Expr := do
  let left := (← inferType proof).getAppArgs[1]!
  let type ← inferType left
  let context ← withLocalDeclD `hole type fun hole => mkLambdaFVars #[hole] (mkApp2 op hole fixed)
  mkCongrArg context proof

private def proveRightInverseUnique (laws : InverseLaws) (x y premise : Expr) : MetaM Expr := do
  let begin ← mkEqSymm (mkApp laws.leftIdentity y)
  let insert ← liftLeft laws.op y (← mkEqSymm (mkApp laws.leftInverse x))
  let move := mkApp3 laws.assoc (mkApp laws.inverse x) x y
  let cancel ← mkCongrArg (mkApp laws.op (mkApp laws.inverse x)) premise
  let finish := mkApp laws.rightIdentity (mkApp laws.inverse x)
  mkEqTrans begin (← mkEqTrans insert (← mkEqTrans move (← mkEqTrans cancel finish)))

private def inverseLemmas (laws : InverseLaws) : MetaM (Array CheckedAlgebraLemma) := do
  let carrier ← inferType laws.unit
  withLocalDeclD `x carrier fun x => withLocalDeclD `y carrier fun y => do
    let op := mkApp2 laws.op
    let inv := mkApp laws.inverse
    let double ← mkEqSymm (← proveRightInverseUnique laws (inv x) x (mkApp laws.leftInverse x))
    let d ← pack "double inverse" (← inferType double) double
    let endTerm := op (inv y) (inv x)
    let regroup := mkApp3 laws.assoc x y endTerm
    let ungroup ← mkEqSymm (mkApp3 laws.assoc y (inv y) (inv x))
    let ycancel ← liftLeft laws.op (inv x) (mkApp laws.rightInverse y)
    let tail ← mkEqTrans ungroup (← mkEqTrans ycancel (mkApp laws.leftIdentity (inv x)))
    let lifted ← mkCongrArg (mkApp laws.op x) tail
    let inverseProof ← mkEqTrans regroup (← mkEqTrans lifted (mkApp laws.rightInverse x))
    let product ← mkEqSymm (← proveRightInverseUnique laws (op x y) endTerm inverseProof)
    let p ← pack "inverse product" (← inferType product) product
    return #[d, p]

private def contextualLemmas (proof : Expr) (op assoc : Expr) (left : Bool) :
    MetaM (Array CheckedAlgebraLemma) := do
  let some (before, _) ← equals? <$> inferType proof | return #[]
  let some (f, a, b) := binary? before | return #[]
  unless f == op do return #[]
  let type ← inferType before
  withLocalDeclD `repairTail type fun tail => do
    let regroup ← if left then mkEqSymm (mkApp3 assoc a b tail) else pure (mkApp3 assoc tail a b)
    let lift ← if left then liftLeft op tail proof else mkCongrArg (mkApp op tail) proof
    let value ← mkEqTrans regroup lift
    return #[← pack "contextual reassociation" (← inferType value) value]

private def instantiateLaw (scope : Array LocalDecl) (expected : Expr) : MetaM (Option Expr) :=
  withoutModifyingState do
    for declaration in scope do
      let saved ← Meta.saveState
      let (vars, _, conclusion) ← forallMetaTelescopeReducing declaration.type
      if (equals? conclusion).isSome && (← isDefEq conclusion expected) then
        let evidence ← instantiateMVars (mkAppN declaration.toExpr vars)
        unless evidence.hasMVar do return some evidence
      saved.restore
    return none

private def signedProducts (p : Tower.Profile) (laws : InverseLaws) (target : Expr) (locals : Array LocalDecl) :
    MetaM (Array CheckedAlgebraLemma) := do
  let carrier ← inferType laws.unit
  let unaryType ← mkArrow carrier carrier
  let binaryType ← mkArrow carrier unaryType
  let scope ← locals.filterM fun d => isProp d.type
  let mut out := #[]
  for multiplication in locals do
    let mul := multiplication.toExpr
    unless (Tower.enabled p `signedProducts).any (fun v =>
        v.args[0]? == some mul && v.args.extract 2 5 == #[laws.op,laws.unit,laws.inverse]) do continue
    if mul == laws.op || !target.containsFVar multiplication.fvarId then continue
    unless ← withoutModifyingState (isDefEq multiplication.type binaryType) do continue
    let candidates ← withLocalDeclD `a carrier fun a => withLocalDeclD `b carrier fun b => do
      let mut candidates := #[]
      for left in [true, false] do
        let apply := if left then (fun x => mkApp2 mul x b) else (fun x => mkApp2 mul b x)
        let negative := mkApp laws.inverse a
        let sum := mkApp2 laws.op a negative
        let product := apply a
        let signed := apply negative
        let distribution ← mkEq (apply sum) (mkApp2 laws.op product signed)
        let some dist ← instantiateLaw scope distribution | continue
        let some zero ← instantiateLaw scope (← mkEq (apply laws.unit) laws.unit) | continue
        let context ← withLocalDeclD `hole carrier fun hole => mkLambdaFVars #[hole] (apply hole)
        let elimination ← mkCongrArg context (mkApp laws.rightInverse a)
        let productCancels ← mkEqTrans (← mkEqSymm dist) (← mkEqTrans elimination zero)
        let proof ← proveRightInverseUnique laws product signed productCancels
        candidates := candidates.push (← pack "signed multiplication" (← inferType proof) proof)
      return candidates
    out := out ++ candidates
  return out

/-- Discharge the residual commuting equation under a two-sided inverse assumption.
    The operation and every law are arguments; no algebraic instances are imported. -/
theorem commuteInverse {A : Type} (op : A → A → A) (one : A)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (lid : ∀ a, op one a = a) (rid : ∀ a, op a one = a)
    (x y z : A) (xy : op x y = one) (yx : op y x = one)
    (xz : op x z = op z x) : op y z = op z y := by
  calc
    op y z = op y (op z one) := by rw [rid]
    _ = op y (op z (op x y)) := by rw [xy]
    _ = op y (op (op z x) y) := by rw [assoc z]
    _ = op y (op (op x z) y) := by rw [xz]
    _ = op y (op x (op z y)) := by rw [assoc x]
    _ = op (op y x) (op z y) := by rw [assoc y]
    _ = op z y := by rw [yx, lid]

private def cancellation (op assoc pair unitProof : Expr) (left : Bool) :
    MetaM (Option CheckedAlgebraLemma) := do
  let some (product, _) ← equals? <$> inferType pair | return none
  let some (f,a,b) := binary? product | return none
  if f != op then return none
  withLocalDeclD `tail (← inferType a) fun tail => do
    let expanded := if left then mkApp2 op a (mkApp2 op b tail) else mkApp2 op (mkApp2 op tail a) b
    let statement ← mkEq expanded tail
    let regroup ← if left then mkEqSymm (mkApp3 assoc a b tail) else pure (mkApp3 assoc tail a b)
    let lift ← if left then liftLeft op tail pair else mkCongrArg (mkApp op tail) pair
    let proof ← mkEqTrans regroup (← mkEqTrans lift (mkApp unitProof tail))
    return some (← pack "associative cancellation" statement proof)

/-- Overlap the left or right child of associativity with an equation reducing
    a product to the neutral element. Both quantified and local equations work. -/
def cancellationOverlaps (goal : MVarId) : MetaM (Array CheckedAlgebraLemma) := goal.withContext do
  let ds ← localDeclarations
  let mut output := #[]
  for d in ds do
    let some (.associative op) ← detect d.type | continue
    for u in ds do
      let some (.identity f unit left) ← detect u.type | continue
      if f != op then continue
      for h in ds do
        unless ← isProp h.type do continue
        let candidate ← forallTelescopeReducing h.type fun xs body => do
          if xs.size > 1 then return none
          let some (lhs,rhs) := equals? body | return none
          let p := mkAppN h.toExpr xs
          if rhs == unit then return ← cancellation op d.toExpr p u.toExpr left
          if lhs == unit then return ← cancellation op d.toExpr (← mkEqSymm p) u.toExpr left
          return none
        if let some c := candidate then output := output.push c
  return output

/-- Transport compatible local rewrites across a distributive operation, keeping
    the shared right argument. The equality is specialized in the current scope. -/
def transportPremises (goal : MVarId) : MetaM (Array CheckedAlgebraLemma) := goal.withContext do
  let ds ← localDeclarations
  let mut facts := #[]
  for d in ds do
    let some (lhs,rhs) := equals? d.type | continue
    let some (f,a,z) := binary? lhs | continue
    let some (g,b,w) := binary? rhs | continue
    if f == g && a == b then facts := facts.push (f,a,z,w,d.toExpr)
  let mut out := #[]
  for (f,a,z,w,h) in facts do
    for (g,b,r,s,k) in facts do
      if f != g || a == b || r != z || s != w then continue
      for d in ds do
        let result ← forallTelescopeReducing d.type fun xs t => do
          if xs.size != 3 then return none
          let some (left,_) := equals? t | return none
          let some (op,arg,_) := binary? left | return none
          let some (add,_,_) := binary? arg | return none
          if op != f || !add.isFVar then return none
          let sum := mkApp2 add a b
          let l := mkApp2 op sum z
          let u := mkApp2 op sum w
          let target ← mkEq l u
          let p ← mkCongr (← mkCongrArg add h) k
          let some (pl,pr) ← equals? <$> inferType p | return none
          let some dl ← instantiateLaw #[d] (← mkEq l pl) | return none
          let some dr ← instantiateLaw #[d] (← mkEq u pr) | return none
          let proof ← mkEqTrans dl (← mkEqTrans p (← mkEqSymm dr))
          return some (← pack "distributive transport" target proof)
        if let some c := result then out := out.push c
  return out

/-- If two contexts reduce to the same unit, rewrite the larger with the
    smaller and normalize the remaining context. Each reduction is strict. -/
def reducePremises (goal : MVarId) : MetaM (Array CheckedAlgebraLemma) := goal.withContext do
  let ds ← localDeclarations
  let mut rules : SimpTheorems := {}
  let mut pool : Array (Expr × Expr × Expr) := #[]
  for d in ds do
    if let some (.identity _ _ _) ← detect d.type then
      rules ← rules.add (.fvar d.fvarId) #[] d.toExpr
    if let some (a,b) := equals? d.type then
      if a.isApp && !b.isApp then pool := pool.push (a,b,d.toExpr)
  let mut result := #[]
  let mut seen := pool.map (·.1)
  for step in [:20] do
    let mut made := false
    for (a,unit,ha) in pool do
      for (b,unit',hb) in pool do
        if unit != unit' || a == b || !b.isApp || !(a.find? (· == b)).isSome then continue
        let simps ← rules.add (.other (Name.num `reduction step)) #[] hb
        let ctx ← Simp.mkContext {maxSteps := 500} #[simps] (← getSimpCongrTheorems)
        let (r,_) ← simp a ctx
        if r.expr == unit || seen.contains r.expr then continue
        let need ← mkEq r.expr unit
        let evidence ← mkEqTrans (← mkEqSymm (← r.getProof)) ha
        result := result.push (← pack "reduced premise" need evidence)
        pool := pool.push (r.expr,unit,evidence)
        seen := seen.push r.expr
        made := true
        if result.size >= 20 then return result
    if !made then break
  return result

private def given (ps : Array Expr) (a b : Expr) : MetaM (Option Expr) := do
  for p in ps do
    let some (l,r) ← equals? <$> inferType p | continue
    if a == l && b == r then return some p
    if b == l && a == r then return some (← mkEqSymm p)
  return none

/-- Solve one commuting residual and lift through a product by associativity. -/
private partial def commute (op assoc x t : Expr) (ps : Array Expr)
    (laws : Array (Kind × Expr)) : MetaM (Option Expr) := do
  let mul := mkApp2 op
  if x == t then return some (← mkEqRefl (mul x t))
  if let some p ← given ps (mul x t) (mul t x) then return some p
  if let some (f,a,b) := binary? t then
    if f == op then
      let some ca ← commute op assoc x a ps laws | return none
      let some cb ← commute op assoc x b ps laws | return none
      let p ← mkEqTrans (← mkEqSymm (mkApp3 assoc x a b)) (← liftLeft op b ca)
      let q ← mkEqTrans (mkApp3 assoc a x b) (← mkCongrArg (mkApp op a) cb)
      return some (← mkEqTrans p (← mkEqTrans q (← mkEqSymm (mkApp3 assoc a b x))))
  for (kind,lid) in laws do
    let .identity f e true := kind | continue
    if f != op then continue
    let some (_,rid) := laws.find? (fun (k,_) => match k with
      | .identity g u false => g == op && e == u | _ => false) | continue
    for p in ps do
      let some (l,r) ← equals? <$> inferType p | continue
      let some (g,y,z) := binary? l | continue
      unless g == op && r == e && z == x do continue
      let some inv ← given ps (mul x y) e | continue
      let some h ← given ps (mul y t) (mul t y) | continue
      return some (← mkAppM ``commuteInverse #[op,e,assoc,lid,rid,y,x,t,p,inv,h])
  return none

def commutingGap (goal : MVarId) : MetaM (Option CheckedAlgebraLemma) := goal.withContext do
  let some (lhs,rhs) ← equals? <$> goal.getType | return none
  let some (op,x,t) := binary? lhs | return none
  if rhs != mkApp2 op t x then return none
  let mut laws := #[]
  let mut ps := #[]
  for d in ← localDeclarations do
    if let some k ← detect d.type then laws := laws.push (k,d.toExpr)
    if (equals? d.type).isSome then ps := ps.push d.toExpr
  for (k,a) in laws do
    let .associative f := k | continue
    if op != f then continue
    -- Publish the smaller equation about one factor. Re-use it as a local rule
    -- when composing the generalized helper on the enclosing product.
    let some (g,l,r) := binary? t | continue
    if g != op then continue
    let some ca ← commute op a x l ps laws | continue
    let some _ ← commute op a x r ps laws | continue
    let need ← mkEq (mkApp2 op x l) (mkApp2 op l x)
    return some (← pack "commuting factor" need ca)
  return none

def composeCommutation (goal : MVarId) (extra : Expr) : MetaM (Option Expr) := goal.withContext do
  let some (lhs,rhs) ← equals? <$> goal.getType | return none
  let some (op,x,t) := binary? lhs | return none
  if rhs != mkApp2 op t x then return none
  let mut laws := #[]
  let mut ps := #[extra]
  for d in ← localDeclarations do
    if let some k ← detect d.type then laws := laws.push (k,d.toExpr)
    if (equals? d.type).isSome then ps := ps.push d.toExpr
  for (k,a) in laws do
    let .associative f := k | continue
    if op == f then return ← commute op a x t ps laws
  return none

/-- Instantiate idempotence at x + 1 and expand the product in two ways.
    The fixed-point equation d + s = s yields d = 0 by right cancellation.
    This is a built-in inference schema. The resulting proof is closed over
    its actual arguments and checked before it can activate any other job. -/
private def expandSquare (p : Tower.Profile) (v : Tower.View) : MetaM CheckedAlgebraLemma := do
  let #[mul,one,op,zero,neg] := v.args | throwError "ill-shaped ring"
  let gr ← fromGroup p op zero neg
  let idem ← Tower.evidence p `idem #[mul]
  let dl ← Tower.evidence p `distL #[mul,op]
  let dr ← Tower.evidence p `distR #[mul,op]
  let unitL ← Tower.evidence p `idL #[mul,one]
  let unitR ← Tower.evidence p `idR #[mul,one]
  withLocalDeclD `item (← inferType zero) fun x => do
    let s := mkApp2 op x one
    let d := mkApp2 op x x
    let collapse ← mkCongr (← mkCongrArg op (mkApp idem x)) (mkApp unitR x)
    let lhs ← mkEqTrans (mkApp3 dl x x one) collapse
    let sum ← mkCongr (← mkCongrArg op lhs) (mkApp unitL s)
    let product ← mkEqTrans (mkApp3 dr x one s) sum
    let fixed ← mkEqTrans (← mkEqSymm product) (mkApp idem s)
    let u := mkApp neg s
    let eliminate := mkApp gr.rightInverse s
    let insert ← mkCongrArg (mkApp op d) (← mkEqSymm eliminate)
    let start ← mkEqTrans (← mkEqSymm (mkApp gr.rightIdentity d)) insert
    let move ← mkEqSymm (mkApp3 gr.assoc d s u)
    let finish ← mkEqTrans (← liftLeft op u fixed) eliminate
    let proof ← mkEqTrans start (← mkEqTrans move finish)
    pack "idempotence expansion and cancellation" (← mkEq d zero) proof

/-- Reuse only the checked evidence for the doubling equation. -/
def activatedInverses (p : Tower.Profile) : MetaM (Array CheckedAlgebraLemma) := do
  let mut out := #[]
  for v in Tower.enabled p `selfInverse do
    let #[op,zero,neg] := v.args | continue
    let shape ← fromGroup p op zero neg
    let doubling ← Tower.evidence p `doubleZero #[op,zero]
    let c ← withLocalDeclD `item (← inferType zero) fun x => do
      let proof ← mkEqSymm (← proveRightInverseUnique shape x x (mkApp doubling x))
      pack "activated self inverse" (← mkEq (mkApp neg x) x) proof
    out := out.push c
  return out

def structuredLemmas (goal : MVarId) (p : Tower.Profile) (root : Bool) :
    MetaM (Array CheckedAlgebraLemma) := goal.withContext do
  let locals ← localDeclarations
  let mut premises := #[]
  for d in locals do
    if (equals? d.type).isSome then premises := premises.push d.toExpr
  let target ← goal.getType
  let mut candidates := #[]
  if root then
    for view in Tower.enabled p `expandSquare do
      candidates := candidates.push (← expandSquare p view)
  for view in Tower.enabled p `reassociate do
    let #[op] := view.args | continue
    unless op.isFVar && target.containsFVar op.fvarId! do continue
    let proof ← Tower.evidence p `assoc #[op]
    for group in Tower.enabled p `invert do
      let #[f,unit,inv] := group.args | continue
      if f == op && inv.isFVar && target.containsFVar inv.fvarId! then
        let shape ← fromGroup p op unit inv
        candidates := candidates ++ (← inverseLemmas shape) ++ (← signedProducts p shape target locals)
    for premise in premises do
      for direction in [false, true] do
        let evidence ← if direction then mkEqSymm premise else pure premise
        candidates := candidates ++ (← contextualLemmas evidence op proof true)
        candidates := candidates ++ (← contextualLemmas evidence op proof false)
  return candidates.extract 0 8

end LeanHammerPlusPlus.AlgITP
