import LeanHammerPlusPlus.Repair

open Lean Meta

namespace LeanHammerPlusPlus

def localDeclarations : MetaM (Array LocalDecl) := do
  let mut out := #[]
  for decl in ← getLCtx do
    if !decl.isImplementationDetail then out := out.push decl
  pure out

private partial def constants (e : Expr) (found : Array Name := #[]) : Array Name :=
  if found.size >= 80 then found
  else match e with
  | .const n _ => if found.contains n then found else found.push n
  | .app f x => constants x (constants f found)
  | .lam _ t b _ | .forallE _ t b _ => constants b (constants t found)
  | .letE _ t v b _ => constants b (constants v (constants t found))
  | .mdata _ e | .proj _ _ e => constants e found
  | _ => found

def studyDefinitions (targets : Array Expr) : MetaM (Array Name) := do
  let env ← getEnv
  pure <| (targets.foldl (fun acc e => constants e acc) #[]).filter fun n =>
    let label := n.toString
    (label.startsWith "Scope" || label.startsWith "AlgITP.") &&
      (match env.find? n with | some (.defnInfo _) => true | _ => false)

def simpContextFor (target : Expr) : MetaM Simp.Context := do
  let mut simpSet ← getSimpTheorems
  for name in ← studyDefinitions #[target] do
    simpSet ← simpSet.addDeclToUnfold name
  for lemma in [`AlgITP.castRefl, `AlgITP.castCons, `AlgITP.vgetConsSucc,
      `AlgITP.parityRel, `AlgITP.sumRel, `AlgITP.residueRel] do
    if (← getEnv).contains lemma then simpSet ← simpSet.addConst lemma
  for decl in ← localDeclarations do
    if ← isProp decl.type then
      try
        simpSet ← simpSet.add (.fvar decl.fvarId) #[] decl.toExpr
      catch _ => pure ()
  Simp.mkContext {maxSteps := 700} #[simpSet] (← getSimpCongrTheorems)

private partial def reify (e : Expr) : StateM (Array Expr) (Term Nat) := do
  match e with
  | .app f a => pure (.app (← reify f) (← reify a))
  | .mdata _ e => reify e
  | _ =>
    let atoms ← get
    if let some i := atoms.idxOf? e then return .atom i
    set (atoms.push e)
    pure (.atom atoms.size)

private def decode (atoms : Array Expr) : Term Nat → Expr
  | .atom i => atoms[i]!
  | .app f a => mkApp (decode atoms f) (decode atoms a)

private def plug (atoms : Array Expr) (value : Expr) : Context Nat → Expr
  | .hole => value
  | .inFn frame arg => mkApp (plug atoms value frame) (decode atoms arg)
  | .inArg fn frame => mkApp (decode atoms fn) (plug atoms value frame)

structure BridgePlan where
  gap : Expr
  context : Expr
  start : Expr
  finish : Expr

private def asEquality (proof : Expr) : MetaM Expr := do
  if (← inferType proof).isAppOfArity ``Iff 2 then mkAppM ``propext #[proof]
  else pure proof

/-- The selected gap comes from simplifier proofs and the executable one-hole factorer. -/
def equalityBridge (target : Expr) : MetaM BridgePlan := do
  let target ← whnf target
  unless target.isAppOfArity ``Eq 3 do throwError "target is not an equality"
  let #[_, lhs, rhs] := target.getAppArgs | throwError "malformed equality"
  let ctx ← simpContextFor target
  let (left, _) ← simp lhs ctx
  let (right, _) ← simp rhs ctx
  let ((lt, rt), atoms) := (do pure (← reify left.expr, ← reify right.expr) :
    StateM (Array Expr) (Term Nat × Term Nat)).run #[]
  let plan := factor lt rt
  let a := decode atoms plan.leftResidual
  let b := decode atoms plan.rightResidual
  let ty ← inferType a
  unless ← isDefEq ty (← inferType b) do throwError "dependent residual requires transport"
  let gap ← mkEq a b
  if ← withoutModifyingState (isDefEq target gap) then throwError "bridge repeats the target"
  let hole ← withLocalDeclD `bridgeHole ty fun v => mkLambdaFVars #[v] (plug atoms v plan.context)
  let start ← asEquality (← left.getProof)
  let finish ← asEquality (← right.getProof)
  -- Check the continuation against the original target before proposing a helper.
  withLocalDeclD `bridgeCheck gap fun v => do
    let rebuilt ← mkAppM ``bridgeSound #[hole, start, v, finish]
    unless ← isDefEq (← inferType rebuilt) target do throwError "bridge reconstruction changed target"
  pure ⟨gap, hole, start, finish⟩

def BridgePlan.close (plan : BridgePlan) (helper : Expr) : MetaM Expr :=
  mkAppM ``bridgeSound #[plan.context, plan.start, helper, plan.finish]

end LeanHammerPlusPlus
