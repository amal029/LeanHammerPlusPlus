import Lean

namespace LeanHammerPlusPlus.Projection

abbrev Constraint := Nat × Nat

def Satisfies {α : Type u} (assign : Nat → α) (constraints : List Constraint) : Prop :=
  ∀ edge ∈ constraints, assign edge.1 = assign edge.2

def merge (representative : Nat → Nat) (edge : Constraint) : Nat → Nat :=
  fun port =>
    if representative port = representative edge.2 then representative edge.1
    else representative port

def project : List Constraint → Nat → Nat
  | [] => id
  | edge :: rest => merge (project rest) edge

theorem merge_preserves_aliases {representative : Nat → Nat} {a b : Nat}
    (edge : Constraint) (h : representative a = representative b) :
    merge representative edge a = merge representative edge b := by
  simp only [merge, h]

theorem merge_satisfies_current (representative : Nat → Nat) (edge : Constraint) :
    merge representative edge edge.1 = merge representative edge edge.2 := by
  by_cases h : representative edge.1 = representative edge.2 <;> simp [merge, h]

theorem project_satisfies (constraints : List Constraint) :
    Satisfies (project constraints) constraints := by
  induction constraints with
  | nil => simp [Satisfies]
  | cons edge rest ih =>
    intro e member
    rcases List.mem_cons.mp member with equal | member
    · subst e
      exact merge_satisfies_current (project rest) edge
    · exact merge_preserves_aliases edge (ih e member)

/-- Every satisfying sort assignment factors through the computed representatives. -/
theorem project_factors {α : Type u} (assign : Nat → α) (constraints : List Constraint)
    (valid : Satisfies assign constraints) (port : Nat) :
    assign (project constraints port) = assign port := by
  induction constraints generalizing port with
  | nil => rfl
  | cons edge rest ih =>
    have restValid : Satisfies assign rest := fun e h => valid e (List.mem_cons_of_mem _ h)
    have edgeValid := valid edge (List.mem_cons_self ..)
    simp only [project, merge]
    split
    · rename_i same
      rw [ih restValid edge.1, ← ih restValid port, same, ih restValid edge.2]
      exact edgeValid
    · exact ih restValid port

theorem project_principal {α : Type u} (assign : Nat → α) (constraints : List Constraint)
    (valid : Satisfies assign constraints) {a b : Nat}
    (identified : project constraints a = project constraints b) : assign a = assign b :=
  (project_factors assign constraints valid a).symm.trans
    ((congrArg assign identified).trans (project_factors assign constraints valid b))

theorem project_idempotent (constraints : List Constraint) (port : Nat) :
    project constraints (project constraints port) = project constraints port :=
  project_factors (project constraints) constraints (project_satisfies constraints) port

/-- An undirected closure is conservative, and retains all dependencies. -/
def support (dependencies : List Constraint) (roots : List Nat) (port : Nat) : Bool :=
  roots.any fun root => project dependencies root == project dependencies port

theorem support_includes_root {dependencies : List Constraint} {roots : List Nat} {port : Nat}
    (h : port ∈ roots) : support dependencies roots port = true := by
  exact List.any_eq_true.mpr ⟨port, h, by simp⟩

theorem support_preserves_dependency {dependencies : List Constraint} {roots : List Nat} {a b : Nat}
    (h : (a, b) ∈ dependencies) (kept : support dependencies roots a = true) :
    support dependencies roots b = true := by
  have same := project_satisfies dependencies (a, b) h
  unfold support at *
  simpa only [same] using kept

/-- A directed support set keeps each dependency of every retained declaration. -/
structure ClosedSupport (dependencies : List Constraint) (roots : List Nat) where
  retained : List Nat
  keepsRoots : ∀ root ∈ roots, root ∈ retained
  keepsDependencies : ∀ edge ∈ dependencies, edge.1 ∈ retained → edge.2 ∈ retained

private def grow (dependencies : List Constraint) (retained : List Nat) : List Nat :=
  dependencies.foldl (fun acc edge =>
    if acc.contains edge.1 && !(acc.contains edge.2) then edge.2 :: acc else acc) retained

/-- Lean's reflected dependency graph is checked at the boundary of the pure algorithm. -/
def closeSupport (dependencies : List Constraint) (roots : List Nat) :
    Option (ClosedSupport dependencies roots) := do
  let closed := fun retained : List Nat => dependencies.all fun edge =>
    !(retained.contains edge.1) || retained.contains edge.2
  let retained := (List.range (dependencies.length + 1)).foldl
    (fun retained _ => if closed retained then retained else grow dependencies retained) roots
  if keeps : roots.all (retained.contains ·) = true then
    if deps : closed retained = true then
      return ⟨retained,
        fun root h => List.contains_iff_mem.mp (List.all_eq_true.mp keeps root h),
        fun edge h left => by
          have ok := List.all_eq_true.mp deps edge h
          simp only [List.contains_iff_mem.mpr left, Bool.not_true, Bool.false_or] at ok
          exact List.contains_iff_mem.mp ok⟩
    else none
  else none

theorem closeSupport_correct {dependencies : List Constraint} {roots : List Nat}
    {result : ClosedSupport dependencies roots} (_ : closeSupport dependencies roots = some result) :
    (∀ r ∈ roots, r ∈ result.retained) ∧
      ∀ e ∈ dependencies, e.1 ∈ result.retained → e.2 ∈ result.retained :=
  ⟨result.keepsRoots, result.keepsDependencies⟩

end LeanHammerPlusPlus.Projection
