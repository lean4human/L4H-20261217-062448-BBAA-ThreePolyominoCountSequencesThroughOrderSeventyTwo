import Mathlib.Logic.Relation

open Relation

/-- A transition between contracted vertices retains a witness edge. -/
def contractedRelation {α β : Type*} (project : α → β) (edge : α → α → Prop)
    (a b : β) : Prop :=
  ∃ x y, edge x y ∧ project x = a ∧ project y = b

/-- Contracting connected fibers preserves reachability, including paths
that enter and leave a processed component at different frontier cells. -/
theorem reachable_iff_contracted {α β : Type*}
    {project : α → β} {edge : α → α → Prop} {x y : α}
    (fiberConnected : ∀ a b, project a = project b → ReflTransGen edge a b) :
    ReflTransGen edge x y ↔ ReflTransGen (contractedRelation project edge) (project x) (project y) := by
  constructor
  · intro path
    induction path with
    | refl => exact .refl
    | @tail a b path step ih =>
      exact ih.tail ⟨a, b, step, rfl, rfl⟩
  · generalize hx : project x = a
    generalize hy : project y = b
    intro path
    induction path generalizing y with
    | refl => exact fiberConnected x y (hx.trans hy.symm)
    | @tail a b path step ih =>
      obtain ⟨u, v, neighbor, hu, hv⟩ := step
      exact ((ih hu).tail neighbor).trans (fiberConnected v y (hv.trans hy.symm))

/-- A component with no outgoing edge cannot first connect to the rest of
the shape after the scan advances. -/
theorem reachable_stays_in_closed_component {α : Type*} {edge : α → α → Prop}
    {component : α → Prop} {x y : α}
    (closed : ∀ a b, component a → edge a b → component b)
    (inComponent : component x) (path : ReflTransGen edge x y) : component y := by
  induction path with
  | refl => exact inComponent
  | tail path step ih => exact closed _ _ ih step

#print axioms reachable_iff_contracted
#print axioms reachable_stays_in_closed_component
