import LeanHammerPlusPlus.AlgITP.CollectionLoop
import LeanHammerPlusPlus.AlgITP.Equality
import LeanHammerPlusPlus.Bridge
import Lean.Util.CollectLevelParams

open Lean Meta Elab Tactic

namespace LeanHammerPlusPlus.AlgITP

private def binary (op term : Expr) : Option (Expr × Expr) := do
  let #[x, y] := term.getAppArgs | none
  if term.getAppFn == op then some (x, y) else none

private partial def factors (op term : Expr) (opaqueTerms : Array Expr := #[]) : List Expr :=
  if opaqueTerms.contains term then [term]
  else if let some (a, b) := binary op term then factors op a opaqueTerms ++ factors op b opaqueTerms
  else [term]

private partial def nodes (term : Expr) : List Expr :=
  term :: (term.getAppArgs.toList.flatMap nodes)

private def product (op : Expr) : List Expr → MetaM Expr
  | [] => throwError "empty product"
  | [term] => pure term
  | term :: rest => return mkApp2 op term (← product op rest)

private def equality (type : Expr) : MetaM (Expr × Expr) := do
  let type ← whnf type
  let #[_, lhs, rhs] := type.getAppArgs | throwError "expected equality"
  unless type.isAppOf ``Eq do throwError "expected equality"
  return (lhs, rhs)

private def centralTerms (op rhs : Expr) (laws : Array LocalDecl) : MetaM (Array Expr) := do
  let mut found := #[]
  for law in laws do
    let matchingTerms ← withoutModifyingState do
      let (args, _, body) ← forallMetaTelescopeReducing law.type
      unless body.isAppOfArity ``Eq 3 do return #[]
      let some (a, b) := binary op body.getAppArgs[1]! | return #[]
      unless binary op body.getAppArgs[2]! == some (b, a) &&
          a.isApp && args.contains b && !(nodes a).contains b do return #[]
      let mut matched := #[]
      for term in nodes rhs do
        if !term.isApp then continue
        let saved ← Meta.saveState
        if ← isDefEq a term then matched := matched.push term
        saved.restore
      return matched
    for term in matchingTerms do unless found.contains term do found := found.push term
  return found

private structure Cancellation where
  assoc : Expr
  identity : Expr
  inverseLaw : Expr
  inv : Expr

private def cancellation (op : Expr) (laws : Array LocalDecl) : MetaM Cancellation := do
  let mut associativity := none
  let mut units : Array (Expr × Expr) := #[]
  let mut inverses : Array (Expr × Expr × Expr) := #[]
  for law in laws do
    let shape ← forallTelescopeReducing law.type fun args body => do
      let noneFound : Option (Nat × Expr × Expr) := none
      unless body.isAppOfArity ``Eq 3 do return noneFound
      let lhs := body.getAppArgs[1]!
      let rhs := body.getAppArgs[2]!
      let some (a, b) := binary op lhs | return noneFound
      if let #[x, y, z] := args then
        if binary op a == some (x, y) && b == z && binary op rhs == some (x, mkApp2 op y z) then
          return some (0, op, op)
      if let #[x] := args then
        if b == x && rhs == x && !a.containsFVar x.fvarId! then return some (1, a, op)
        if a == x && b.getAppArgs == #[x] && !rhs.containsFVar x.fvarId! then
          return some (2, rhs, b.getAppFn)
      return noneFound
    if let some (kind, unit, inv) := shape then
      match kind with
      | 0 => associativity := some law.toExpr
      | 1 => units := units.push (unit, law.toExpr)
      | _ => inverses := inverses.push (unit, inv, law.toExpr)
  let some assoc := associativity | throwError "word collection requires associativity"
  for (unit, identity) in units do
    if let some (_, inv, inverseLaw) := inverses.find? (·.1 == unit) then
      return ⟨assoc, identity, inverseLaw, inv⟩
  throwError "word collection requires identity and inverse laws"

private def peel (op : Expr) (shape : Cancellation) (value tail : Expr) : MetaM Expr := do
  let inverse := mkApp shape.inv value
  let regroup ← mkEqSymm (mkApp3 shape.assoc value inverse tail)
  let head ← mkCongrArg (← withLocalDeclD `head (← inferType tail) fun x =>
    mkLambdaFVars #[x] (mkApp2 op x tail)) (mkApp shape.inverseLaw value)
  mkEqTrans regroup (← mkEqTrans head (mkApp shape.identity tail))

private def assocProof (assoc left right : Expr) : MetaM Expr := do
  let mut rules : SimpTheorems := {}
  rules ← rules.add (.fvar assoc.fvarId!) #[] assoc
  let ctx ← Simp.mkContext { maxSteps := 300 } #[rules] (← getSimpCongrTheorems)
  let (leftNorm, _) ← simp left ctx
  let (rightNorm, _) ← simp right ctx
  unless ← isDefEq leftNorm.expr rightNorm.expr do throwError "associative normal forms differ"
  mkEqTrans (← leftNorm.getProof) (← mkEqSymm (← rightNorm.getProof))

private def chooseCorrection (op raw : Expr) (laws : Array LocalDecl) : MetaM Expr := do
  let word := factors op raw
  let right ← product op word
  let left := match word with
    | [] => right
    | x :: rest => rest.foldl (mkApp2 op) x
  let fit (candidate : Expr) : MetaM Nat := do
    let mut score := 0
    for law in laws do
      let result ← withoutModifyingState do
        let (_, _, body) ← forallMetaTelescopeReducing law.type
        let mut score := 0
        for pattern in nodes body do
          if pattern.isApp && pattern.getAppFn == candidate.getAppFn then
            let same ← withoutModifyingState (isDefEq pattern candidate)
            if same then score := max score (nodes pattern).length
        return score
      score := max score result
    return score
  return if (← fit right) ≥ (← fit left) then right else left

/-- Infer and prove the first word swap, then use the archived Lean collection loop. -/
def collectWord (goal : MVarId) : TacticM Unit := goal.withContext do
  let laws ← (← localDeclarations).filterM fun decl => isProp decl.type
  if laws.size < 6 || laws.any (fun law => law.userName.toString.startsWith "given") then
    throwError "word collection requires unconditional group laws"
  let (left, right) ← equality (← goal.getType)
  let op := left.getAppFn
  unless op.isFVar do throwError "word collection requires a scoped operation"
  let central ← centralTerms op right laws
  if central.isEmpty then throwError "no central factors in the target word"
  let order := (factors op right central).eraseDups
  let input := (factors op left central).toArray
  let some index := (List.range (input.size - 1)).find? (fun i =>
      order.idxOf input[i]! > order.idxOf input[i + 1]!) | throwError "word has no inversion"
  let high := input[index]!
  let low := input[index + 1]!
  unless high.isFVar && low.isFVar do throwError "word swap requires two variable factors"
  let shape ← cancellation op laws
  let before := mkApp2 op high low
  let inner := mkApp2 op (mkApp shape.inv low) before
  let raw := mkApp2 op (mkApp shape.inv high) inner
  let correction ← chooseCorrection op raw laws
  let after := mkApp2 op low (mkApp2 op high correction)
  let schema ← abstractGap (← mkEq before after) #[shape.assoc, shape.identity, shape.inverseLaw]
  let regroup ← assocProof shape.assoc correction raw
  let bracket ← mkCongrArg (← withLocalDeclD `tail (← inferType before) fun x =>
    mkLambdaFVars #[x] (mkApp2 op low (mkApp2 op high x))) regroup
  let collapseHigh ← mkCongrArg (mkApp op low) (← peel op shape high inner)
  let evidence ← mkEqSymm (← mkEqTrans bracket
    (← mkEqTrans collapseHigh (← peel op shape low before)))
  let value ← mkLambdaFVars schema.arguments evidence
  let name ← mkAuxDeclName `lhHelper
  let levels := ((Lean.collectLevelParams {} schema.type).collect value).params.toList
  addDecl (.thmDecl { name, levelParams := levels, type := schema.type, value })
  archiveHelper name
  let seed ← schema.instantiate (mkConst name (levels.map Level.param)) (← mkEq before after)
  let pre := (input.extract 0 index).toList
  let post := (input.extract (index + 2) input.size).toList
  let context ← withLocalDeclD `swap (← inferType before) fun hole => do
    mkLambdaFVars #[hole] (← product op (pre ++ [hole] ++ post))
  let regroupRoot ← assocProof shape.assoc left (mkApp context before).headBeta
  let shifted := (mkApp context after).headBeta
  let first ← mkEqTrans regroupRoot (← mkCongrArg context seed)
  let remaining ← mkFreshExprSyntheticOpaqueMVar (← mkEq shifted right)
  goal.assign (← mkEqTrans first remaining)
  let (localSeed, residual) ← remaining.mvarId!.note `swap_seed seed
  setGoals [residual]
  residual.withContext do
    let mulIdent := mkIdent (← op.fvarId!.getDecl).userName
    let assocIdent := mkIdent (← shape.assoc.fvarId!.getDecl).userName
    let seedIdent := mkIdent (← localSeed.getDecl).userName
    evalTactic (← `(tactic| collection_loop $mulIdent:ident $assocIdent:ident $seedIdent:ident))

end LeanHammerPlusPlus.AlgITP
