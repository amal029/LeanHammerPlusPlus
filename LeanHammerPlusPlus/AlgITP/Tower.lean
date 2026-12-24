import Lean
open Lean Meta

namespace LeanHammerPlusPlus.AlgITP.Tower

/-- A view is indexed by actual operation expressions. The role of the first
argument is always the operation being equipped. For a semiring the arguments
are multiplication, one, addition, zero, in that order. -/
structure View where
  kind : Name
  args : Array Expr
  evidence : Option Expr := none
  deriving Inhabited
abbrev Profile := Array View
structure Pattern where
  kind : Name
  slots : List Nat
structure Plugin where
  output : Pattern
  needs : List Pattern
  actions : List Name := []

/-- Variables in a plugin are local slots, unified across all prerequisites.
These are positive rules, with no default inheritance through name order. -/
def plugins : List Plugin := [
  ⟨⟨`semigroup,[0]⟩, [⟨`assoc,[0]⟩], [`reassociate]⟩,
  ⟨⟨`monoid,[0,1]⟩, [⟨`semigroup,[0]⟩,⟨`idL,[0,1]⟩,⟨`idR,[0,1]⟩], [`cancel]⟩,
  ⟨⟨`commutative_monoid,[0,1]⟩, [⟨`monoid,[0,1]⟩,⟨`comm,[0]⟩], []⟩,
  ⟨⟨`group,[0,1,2]⟩, [⟨`monoid,[0,1]⟩,⟨`invL,[0,1,2]⟩,⟨`invR,[0,1,2]⟩], [`invert,`collect]⟩,
  ⟨⟨`abelian_group,[0,1,2]⟩, [⟨`group,[0,1,2]⟩,⟨`commutative_monoid,[0,1]⟩], []⟩,
  ⟨⟨`semiring,[0,1,2,3]⟩, [⟨`monoid,[0,1]⟩,⟨`commutative_monoid,[2,3]⟩,
    ⟨`distL,[0,2]⟩,⟨`distR,[0,2]⟩,⟨`zeroL,[0,3]⟩,⟨`zeroR,[0,3]⟩], [`transport]⟩,
  ⟨⟨`ring,[0,1,2,3,4]⟩, [⟨`semiring,[0,1,2,3]⟩,⟨`abelian_group,[2,3,4]⟩], [`signedProducts]⟩,
  ⟨⟨`commutative_ring,[0,1,2,3,4]⟩, [⟨`ring,[0,1,2,3,4]⟩,⟨`comm,[0]⟩], []⟩,
  ⟨⟨`boolean_ring,[0,1,2,3,4]⟩, [⟨`commutative_ring,[0,1,2,3,4]⟩,⟨`idem,[0]⟩], [`expandSquare]⟩,
  ⟨⟨`self_inverse_group,[0,1,2]⟩, [⟨`group,[0,1,2]⟩,⟨`doubleZero,[0,1]⟩], [`selfInverse]⟩]

def has (p : Profile) (k : Name) (args : Array Expr) : Bool :=
  p.any fun v => v.kind == k && v.args == args

def enabled (p : Profile) (job : Name) : Profile :=
  p.filter fun v => plugins.any fun r => r.output.kind == v.kind && r.actions.contains job

def evidence (p : Profile) (k : Name) (args : Array Expr) : MetaM Expr := do
  let some v := p.find? (fun v => v.kind == k && v.args == args) | throwError "missing {k}"
  let some h := v.evidence | throwError "no evidence for {k}"
  return h

private def extend (slot : Std.HashMap Nat Expr) (pat : Pattern) (v : View) :
    Option (Std.HashMap Nat Expr) := do
  guard (pat.kind == v.kind && pat.slots.length == v.args.size)
  let mut s := slot
  for i in pat.slots, a in v.args do
    if let some prev := s[i]? then guard (a == prev)
    else s := s.insert i a
  return s

def close (p : Profile) (rules := plugins) : Profile := Id.run do
  let mut known := p
  for _ in [:rules.length + 1] do
    let before := known.size
    for rule in rules do
      let mut rows : Array (Std.HashMap Nat Expr) := #[{}]
      for pat in rule.needs do
        if rows.isEmpty then break
        rows := rows.flatMap fun row => known.filterMap (extend row pat)
      for row in rows do
        let some args := rule.output.slots.mapM (fun k => row[k]?) | continue
        let k := rule.output.kind
        unless has known k args.toArray do known := known.push ⟨k,args.toArray,none⟩
    if before == known.size then break
  return known

/-- Match laws of homogeneous, anonymous operations without consulting the
conclusion, local names, tactic arguments or input metadata. -/
private def pattern (xs : Array Expr) (l r : Expr) : Option (Name × Array Expr) := do
  guard (l.getAppNumArgs >= 2)
  let a := l.appFn!.appArg!
  let b := l.appArg!
  let op := l.appFn!.appFn!
  guard (op.isFVar || op.getAppFn.isConst)
  let fixed := fun (t : Expr) => !xs.any (fun x => t.containsFVar x.fvarId!)
  let f := mkApp2 op
  if let #[x,y,z] := xs then
    if a == f x y && b == z && r == f x (f y z) then return (`assoc,#[op])
    let plus := a.getAppFn
    if plus.isFVar && plus != op && a == mkApp2 plus x y && b == z &&
       r == mkApp2 plus (f x z) (f y z) then return (`distR,#[op,plus])
    let plus := b.getAppFn
    if plus.isFVar && plus != op && a == x && b == mkApp2 plus y z &&
       r == mkApp2 plus (f x y) (f x z) then return (`distL,#[op,plus])
  if let #[x,y] := xs then
    if a == x && b == y && r == f y x then return (`comm,#[op])
  if let #[x] := xs then
    if a == x && b == x then
      if r == x then return (`idem,#[op])
      if r.isFVar then return (`doubleZero,#[op,r])
    if fixed a && b == x then
      if r == x then return (`idL,#[op,a])
      if r == a then return (`zeroL,#[op,a])
    if fixed b && a == x then
      if r == x then return (`idR,#[op,b])
      if r == b then return (`zeroR,#[op,b])
    if r.isFVar && r != x then
      if b == x && a.getAppArgs == #[x] && a.getAppFn.isFVar then return (`invL,#[op,r,a.getAppFn])
      if a == x && b.getAppArgs == #[x] && b.getAppFn.isFVar then return (`invR,#[op,r,b.getAppFn])
  none

def readLaw (h : Expr) : MetaM (Option View) := do
  let t ← inferType h
  unless t.isForall do return none
  forallTelescope t fun xs body => do
    unless body.isAppOfArity ``Eq 3 && xs.size <= 3 do return none
    let #[carrier,l,r] := body.getAppArgs | return none
    if xs.any (fun x => carrier.containsFVar x.fvarId!) then return none
    for x in xs do
      unless ← isDefEq (← inferType x) carrier do return none
    let binary ← mkArrow carrier (← mkArrow carrier carrier)
    let permutations := match xs with
      | #[x,y,z] => #[xs,#[x,z,y],#[y,x,z],#[y,z,x],#[z,x,y],#[z,y,x]]
      | #[x,y] => #[xs,#[y,x]]
      | _ => #[xs]
    for rev in [false,true] do
      for ys in permutations do
        let some (tag,args) := pattern ys (if rev then r else l) (if rev then l else r) | continue
        if args.any (fun u => xs.any (fun x => u.containsFVar x.fvarId!)) then continue
        unless ← isDefEq (← inferType args[0]!) binary do continue
        let proof ← if !rev && xs == ys then pure h else do
          let p := mkAppN h xs
          mkLambdaFVars ys (← if rev then mkEqSymm p else pure p)
        return some ⟨tag,args,some proof⟩
    return none

def discover (extra : Array Expr := #[]) : MetaM Profile := withoutModifyingState do
  let mut seen := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail && d.type.isForall && (← isProp d.type) then
      if let some v ← readLaw d.toExpr then seen := seen.push v
  for proof in extra do
    if let some v ← readLaw proof then seen := seen.push v
  return close seen

def describe (p : Profile) : MetaM Json := do
  let mut rows := #[]
  for v in p do
    let args ← v.args.mapM fun e => do pure (← ppExpr e).pretty
    let jobs := (plugins.find? (·.output.kind == v.kind)).map (·.actions) |>.getD []
    rows := rows.push (Json.mkObj [("kind",toJson v.kind.toString),("args",toJson args),
      ("primitive", toJson v.evidence.isSome),("jobs",toJson (jobs.map Name.toString))])
  return toJson rows

end LeanHammerPlusPlus.AlgITP.Tower
