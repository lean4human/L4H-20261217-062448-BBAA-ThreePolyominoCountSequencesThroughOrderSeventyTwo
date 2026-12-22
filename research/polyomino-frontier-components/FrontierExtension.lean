import FrontierContraction

open Relation

/-- Crossing edges are traversable in either direction. -/
def extensionRelation {α β : Type*}
    (past : α → α → Prop) (cross : α → β → Prop) (future : β → β → Prop) :
    Sum α β → Sum α β → Prop
  | .inl a, .inl b => past a b
  | .inl a, .inr y => cross a y
  | .inr x, .inl b => cross b x
  | .inr x, .inr y => future x y

/-- A future vertex attaches to a processed component through any of its cells. -/
def frontierAttachments {α κ β : Type*} (component : α → κ) (cross : α → β → Prop)
    (label : κ) (vertex : β) : Prop :=
  ∃ cell, component cell = label ∧ cross cell vertex

/-- The processed region affects continuation reachability through its component labels
and the attachment of each future cell to those labels. -/
theorem reachable_iff_frontier_extension {α κ β : Type*}
    {component : α → κ} {past : α → α → Prop} {cross : α → β → Prop}
    {future : β → β → Prop}
    (edgeWithinComponent : ∀ a b, past a b → component a = component b)
    (componentConnected : ∀ a b, component a = component b → ReflTransGen past a b)
    (x y : Sum α β) :
    ReflTransGen (extensionRelation past cross future) x y ↔
      ReflTransGen
        (extensionRelation (fun _ _ => False) (frontierAttachments component cross) future)
        (Sum.map component id x) (Sum.map component id y) := by
  let project : Sum α β → Sum κ β := Sum.map component id
  let original := extensionRelation past cross future
  let reduced := extensionRelation (fun _ _ => False) (frontierAttachments component cross) future
  change ReflTransGen original x y ↔ ReflTransGen reduced (project x) (project y)
  have liftFiber (a b : Sum α β) (same : project a = project b) :
      ReflTransGen original a b := by
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have sameComponent : component a = component b := Sum.inl.inj same
        exact (componentConnected a b sameComponent).lift Sum.inl (fun _ _ h => h)
      | inr b => cases same
    | inr a =>
      cases b with
      | inl b => cases same
      | inr b =>
        have equal : a = b := Sum.inr.inj same
        rw [equal]
  constructor
  · intro path
    induction path with
    | refl => exact .refl
    | @tail a b path step ih =>
      have stepOrIdentity : ReflTransGen reduced (project a) (project b) := by
        cases a with
        | inl a =>
          cases b with
          | inl b =>
            change ReflTransGen reduced (.inl (component a)) (.inl (component b))
            rw [edgeWithinComponent a b step]
          | inr b => exact .single ⟨a, rfl, step⟩
        | inr a =>
          cases b with
          | inl b => exact .single ⟨b, rfl, step⟩
          | inr b => exact .single step
      exact ih.trans stepOrIdentity
  · intro path
    apply (reachable_iff_contracted liftFiber).mpr
    refine ReflTransGen.mono ?_ _ _ path
    intro a b step
    cases a with
    | inl a =>
      cases b with
      | inl b => exact False.elim step
      | inr b =>
        obtain ⟨cell, label, edge⟩ := step
        exact ⟨.inl cell, .inr b, edge, congrArg Sum.inl label, rfl⟩
    | inr a =>
      cases b with
      | inl b =>
        obtain ⟨cell, label, edge⟩ := step
        exact ⟨.inr a, .inl cell, edge, rfl, congrArg Sum.inl label⟩
      | inr b => exact ⟨.inr a, .inr b, step, rfl, rfl⟩

private theorem extension_connected_iff_summary {α κ β : Type*}
    {component : α → κ} {past : α → α → Prop} {cross : α → β → Prop}
    {future : β → β → Prop}
    (represented : Function.Surjective component)
    (edgeWithinComponent : ∀ a b, past a b → component a = component b)
    (componentConnected : ∀ a b, component a = component b → ReflTransGen past a b) :
    (∀ x y, ReflTransGen (extensionRelation past cross future) x y) ↔
      ∀ x y, ReflTransGen
        (extensionRelation (fun _ _ => False) (frontierAttachments component cross) future)
        x y := by
  have onto : Function.Surjective (Sum.map component (id : β → β)) := by
    intro v
    cases v with
    | inl k =>
      obtain ⟨cell, rfl⟩ := represented k
      exact ⟨.inl cell, rfl⟩
    | inr v => exact ⟨.inr v, rfl⟩
  constructor
  · intro allConnected x y
    obtain ⟨a, rfl⟩ := onto x
    obtain ⟨b, rfl⟩ := onto y
    exact (reachable_iff_frontier_extension edgeWithinComponent componentConnected a b).mp
      (allConnected a b)
  · intro allConnected x y
    exact (reachable_iff_frontier_extension edgeWithinComponent componentConnected x y).mpr
      (allConnected _ _)

/-- Two processed regions with the same component attachments admit the same
connected continuations. Surjectivity ensures that every label represents a
nonempty component, including a component with no remaining attachments. -/
theorem frontier_extension_connected_iff {α α' κ β : Type*}
    {component : α → κ} {past : α → α → Prop} {cross : α → β → Prop}
    {component' : α' → κ} {past' : α' → α' → Prop} {cross' : α' → β → Prop}
    {future : β → β → Prop}
    (represented : Function.Surjective component)
    (represented' : Function.Surjective component')
    (edgeWithinComponent : ∀ a b, past a b → component a = component b)
    (edgeWithinComponent' : ∀ a b, past' a b → component' a = component' b)
    (componentConnected : ∀ a b, component a = component b → ReflTransGen past a b)
    (componentConnected' : ∀ a b, component' a = component' b → ReflTransGen past' a b)
    (sameAttachments : ∀ label vertex,
      frontierAttachments component cross label vertex ↔
        frontierAttachments component' cross' label vertex) :
    (∀ x y, ReflTransGen (extensionRelation past cross future) x y) ↔
      ∀ x y, ReflTransGen (extensionRelation past' cross' future) x y := by
  have attachmentsEqual :
      frontierAttachments component cross = frontierAttachments component' cross' :=
    funext fun label => funext fun vertex => propext (sameAttachments label vertex)
  rw [extension_connected_iff_summary (cross := cross) represented edgeWithinComponent
      componentConnected,
    extension_connected_iff_summary (cross := cross') represented' edgeWithinComponent'
      componentConnected', attachmentsEqual]

#print axioms reachable_iff_frontier_extension
#print axioms frontier_extension_connected_iff
