import LeanHammerPlusPlus.AlgITP.Generalization

/-! Reconstruct generalization evidence from ordinary library packets.
The emitted proof term contains the open body under fresh variables. It
does not invoke the archived generic theorem as a lemma. -/
open Lean Meta
namespace LeanHammerPlusPlus.AlgITP.Store.Generalization

/- A proof term is a shared DAG. Rebuilding it as a tree can require hundreds
   of millions of nodes. Mirror the reference walk on shared subterms,
   keeping distinct entries at distinct binder depths. This is only a
   metaprogram optimization. Both directions are tested on the concrete body
   and the open and closed terms are independently checked by the kernel. -/
private abbrev Memo := Std.HashMap (Nat × ExprStructEq) Expr

private def sharedWalk (var : Nat → Nat → Expr) (sym : Nat → Name → List Level → Expr)
    (d : Nat) (e : Expr) : StateM Memo Expr := do
  let key := (d, ExprStructEq.mk e)
  if let some v := (← get)[key]? then return v
  let out ← match e with
    | .bvar i => pure (var d i)
    | .const n us => pure (sym d n us)
    | .app f a => pure (.app (← sharedWalk var sym d f) (← sharedWalk var sym d a))
    | .lam n t b bi =>
      pure (.lam n (← sharedWalk var sym d t) (← sharedWalk var sym (d+1) b) bi)
    | .forallE n t b bi =>
      pure (.forallE n (← sharedWalk var sym d t) (← sharedWalk var sym (d+1) b) bi)
    | .letE n t v b nd => pure (.letE n (← sharedWalk var sym d t)
        (← sharedWalk var sym d v) (← sharedWalk var sym (d+1) b) nd)
    | .proj n i v => pure (.proj n i (← sharedWalk var sym d v))
    | .mdata m b => pure (.mdata m (← sharedWalk var sym d b))
    | x => pure x
  modify (·.insert key out)
  return out

private def abstractShared (xs : List Key) (e : Expr) : Expr :=
  (sharedWalk (fun _ => Expr.bvar) (bindConst xs) 0 e).run' {}

private def restoreShared (xs : List Key) (e : Expr) : Expr :=
  (sharedWalk (plugVar xs) (fun _ => Expr.const) 0 e).run' {}

structure Certificate where
  slots : Expr
  uniformProof : Expr
  closedProof : Expr
  sourceProof : Expr
  sourceBinding : Expr
  sourceBody : Expr

private structure Reified where
  slots : Expr
  evidence : Expr
  body : Expr
  result : Expr

/-- Peel matching Π and λ binders together. The context of actual fresh
    local variables supplies the kernel check at the open leaf. -/
private def reify (ctx : Array Expr) : List Slot → Expr → Expr → MetaM Reified
  | [], t, p => do
    let value := p.instantiateRev ctx
    let claim := t.instantiateRev ctx
    checkWithKernel (.letE .anonymous claim value (.bvar 0) false)
    unless (← isProp claim) && (← isDefEq (← inferType value) claim) do
      throwError "ill-typed open body"
    let nil := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Slot)
    return ⟨nil, mkApp2 (mkConst ``Uniform.leaf) t p, p, t⟩
  | s :: rest, .forallE n dom b bi, .lam _ actual v _ => do
    unless dom == actual do throwError "lambda and forall domains disagree at {s.label}"
    let localType := dom.instantiateRev ctx
    checkWithKernel localType
    let u ← getLevel localType
    let ctor ←
      if u == .zero then pure ``Uniform.premise
      else if u == .succ .zero then pure ``Uniform.data
      else if u == .succ (.succ .zero) then pure ``Uniform.family
      else throwError "unsupported domain universe {u}"
    if s.role == "law" && u != .zero then throwError "law is not a proposition"
    let r ← withLocalDeclD n localType fun x => reify (ctx.push x) rest b v
    let label := mkApp2 (mkConst ``Slot.mk) (toExpr s.label) (toExpr s.role)
    let slots := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Slot) label r.slots
    let w := mkAppN (mkConst ctor) #[label, r.slots, dom, .lam n dom b bi, .lam n dom r.evidence bi]
    return {r with slots, evidence := w}
  | _, _, _ => throwError "schema is missing a quantified parameter or proof binder"

private def requireType (p t : Expr) : MetaM Unit := do
  if p.hasSorry || p.hasMVar || p.hasFVar || p.hasLooseBVars then
    throwError "incomplete generalization evidence"
  -- An explicit type annotation makes the kernel check the advertised
  -- conclusion as well as the proof's inferred type.
  checkWithKernel (.letE .anonymous t p (.bvar 0) false)
  unless ← isDefEq (← inferType p) t do throwError "generalization conclusion mismatch"

/-- Rebuild the actual generic proof from the expanded body or, for an
    already deduplicated entry, use the concrete instance of the stored
    representative. The two cases are distinguished in the offline audit. -/
def certify (row : Entry) (packet : ConstantInfo) (syms : Array Symbol)
    (claim : Expr) (expanded? : Option Expr := none) : MetaM Certificate := do
  let .thmInfo h := packet | throwError "a theorem packet is required"
  unless safe packet && h.levelParams.isEmpty && row.generic == h.name.toString &&
      row.slots.size == syms.size && !row.generic.isEmpty do
    throwError "inconsistent theorem header"
  if (h.type.getUsedConstants ++ h.value.getUsedConstants).any (fun n =>
      n.toString.startsWith (row.source.scope ++ ".") || n.toString.startsWith "Scope" ||
      n.toString.startsWith "HAMMERPP_" || n.toString.startsWith "LHGeneric_") then
    throwError "nonportable constant in the generic proof"
  requireType h.value h.type
  let mut ks := []
  for s in syms, slot in row.slots do
    let some k := key? s.term | throwError "unsupported parameter {slot.label}"
    unless k.1 == row.source.scope.toName ++ slot.label.toName &&
           slot.role == s.role && s.type == clean (← inferType s.term) do
      throwError "wrong signature declaration {slot.label}"
    ks := k :: ks
  let r ← reify #[] row.slots.toList h.type h.value
  let restored := restoreShared ks r.body
  let source := expanded?.getD restored
  if source.hasFVar || source.hasMVar || source.hasLooseBVars || !wellScoped 0 claim then
    throwError "unbound source variable"
  unless restored == source && abstractShared ks source == r.body do
    throwError "body did not abstract faithfully"
  unless clean (abstractAt ks 0 claim) == clean r.result do
    throwError "statement did not abstract faithfully"
  unless checkFrame row syms source claim h.type do throwError "invalid dependency or domain"
  let closed := mkAppN (mkConst ``g6_generalization_sound) #[r.slots,h.type,r.evidence]
  requireType closed h.type
  let src : Offer := ⟨row,syms,row.generic,"typed",claim,syms.map (·.term),0⟩
  let (binding,_) ← Transport.certify src closed
  let original := mkAppN (mkConst ``g7_round_trip) #[r.slots,h.type,claim,r.evidence,binding]
  requireType original claim
  return ⟨r.slots,r.evidence,closed,original,binding,source⟩

/-- The library's checked target binding and the very same open-body
    certificate yield a proof of both the source and the target. -/
def certifyTransfer (c : Certificate) (o : Offer) : MetaM Expr := do
  let schema ← inferType c.closedProof
  let claim ← inferType c.sourceProof
  let (dst,_) ← Transport.certify o c.closedProof
  let p := mkAppN (mkConst ``g8_generalize_and_transport)
    #[c.slots,schema,claim,o.type,c.uniformProof,c.sourceBinding,dst]
  requireType p (mkApp2 (mkConst ``And) claim o.type)
  return p

end LeanHammerPlusPlus.AlgITP.Store.Generalization
