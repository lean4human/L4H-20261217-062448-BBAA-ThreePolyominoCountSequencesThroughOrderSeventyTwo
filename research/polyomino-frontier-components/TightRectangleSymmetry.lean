-- SPDX-License-Identifier: CC-BY-4.0
import PolyominoBox
import Mathlib.Tactic

namespace TightRectangleSymmetry

/-- The extrema of a normalized nonempty cell set, including both ends of each axis. -/
structure Tight (S : Shape37) (right top : ℤ) : Prop where
  bounds : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 ≤ right ∧ 0 ≤ p.2 ∧ p.2 ≤ top
  left : ∃ p ∈ S, p.1 = 0
  rightmost : ∃ p ∈ S, p.1 = right
  bottom : ∃ p ∈ S, p.2 = 0
  topmost : ∃ p ∈ S, p.2 = top


/-- The rectangle controls apply to the normalization of any shape satisfying
the frozen cut connectivity predicate. -/
theorem normalized_shape_has_tight_rectangle {S : Shape37} {root : Cell37}
    (connected : linked37 root S) :
    ∃ right top : ℤ, Tight (norm37 S) right top ∧ right + top + 1 ≤ (S.card : ℤ) := by
  obtain ⟨right, top, bounds, left, rightmost, bottom, topmost, budget⟩ :=
    PolyominoBox.normalized_tight_rectangle connected
  exact ⟨right, top, ⟨bounds, left, rightmost, bottom, topmost⟩, budget⟩

private theorem low_eq {S : Shape37} {coordinate : Cell37 → ℤ} {z : ℤ}
    (bound : ∀ p ∈ S, z ≤ coordinate p)
    (attained : ∃ p ∈ S, coordinate p = z) :
    low37 coordinate S = z := by
  obtain ⟨p, hp, eq⟩ := attained
  have nonempty : S.Nonempty := ⟨p, hp⟩
  unfold low37
  rw [dite_eq_left nonempty]
  apply le_antisymm
  · rw [← eq]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)
  · obtain ⟨q, hq, eqMin⟩ := Finset.mem_image.mp
      (Finset.min'_mem (S.image coordinate) (nonempty.image coordinate))
    exact (bound q hq).trans_eq eqMin

/-- The normalized horizontal reflection acts within the original tight rectangle. -/
theorem normalized_reflection {S : Shape37} {right top : ℤ} (h : Tight S right top) :
    norm37 (F37 S) = S.image (fun p => (right - p.1, p.2)) := by
  have x : low37 Prod.fst (F37 S) = -right := by
    apply low_eq
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      simp only [reflect37, neg_le_neg_iff]
      exact (h.bounds q hq).2.1
    · obtain ⟨q, hq, hqr⟩ := h.rightmost
      exact ⟨reflect37 q, Finset.mem_image_of_mem _ hq, by simp [reflect37, hqr]⟩
  have y : low37 Prod.snd (F37 S) = 0 := by
    apply low_eq
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact (h.bounds q hq).2.2.1
    · obtain ⟨q, hq, hqb⟩ := h.bottom
      exact ⟨reflect37 q, Finset.mem_image_of_mem _ hq, hqb⟩
  unfold norm37 translate37 offset37
  rw [x, y]
  unfold F37
  rw [Finset.image_image]
  congr 1
  funext p
  exact Prod.ext (by simp [move37, reflect37]; omega) (by simp [move37, reflect37])

/-- The normalized quarter turn swaps the dimensions of the tight rectangle. -/
theorem normalized_quarter_turn {S : Shape37} {right top : ℤ} (h : Tight S right top) :
    norm37 (R37 S) = S.image (fun p => (top - p.2, p.1)) := by
  have x : low37 Prod.fst (R37 S) = -top := by
    apply low_eq
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      simp only [turn37, neg_le_neg_iff]
      exact (h.bounds q hq).2.2.2
    · obtain ⟨q, hq, hqt⟩ := h.topmost
      exact ⟨turn37 q, Finset.mem_image_of_mem _ hq, by simp [turn37, hqt]⟩
  have y : low37 Prod.snd (R37 S) = 0 := by
    apply low_eq
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact (h.bounds q hq).1
    · obtain ⟨q, hq, hql⟩ := h.left
      exact ⟨turn37 q, Finset.mem_image_of_mem _ hq, hql⟩
  unfold norm37 translate37 offset37
  rw [x, y]
  unfold R37
  rw [Finset.image_image]
  congr 1
  funext p
  exact Prod.ext (by simp [move37, turn37]; omega) (by simp [move37, turn37])

/-- Only squares contribute to the quarter-turn fixed-point count. -/
theorem square_of_quarter_turn_fixed {S : Shape37} {right top : ℤ}
    (h : Tight S right top) (invariant : norm37 (R37 S) = S) : right = top := by
  rw [normalized_quarter_turn h] at invariant
  obtain ⟨p, hp, hpR⟩ := h.rightmost
  obtain ⟨q, hq, hqB⟩ := h.bottom
  have hpIn : (top - p.2, p.1) ∈ S := invariant ▸ Finset.mem_image_of_mem _ hp
  have hqIn : (top - q.2, q.1) ∈ S := invariant ▸ Finset.mem_image_of_mem _ hq
  have rt : p.1 ≤ top := (h.bounds _ hpIn).2.2.2
  have tr : top - q.2 ≤ right := (h.bounds _ hqIn).2.1
  omega


/-- Reflecting off-axis cells pairs the two halves. Cells on the axis contribute
one each to the count, including when the axis passes between lattice columns. -/
theorem card_of_reflection_fixed {S : Shape37} {right top : ℤ}
    (h : Tight S right top) (invariant : norm37 (F37 S) = S) :
    S.card = 2 * (S.filter (fun p => 2 * p.1 < right)).card +
      (S.filter (fun p => 2 * p.1 = right)).card := by
  rw [normalized_reflection h] at invariant
  let reflect : Cell37 → Cell37 := fun p => (right - p.1, p.2)
  have twice : Function.Involutive reflect := by
    intro p
    exact Prod.ext (by dsimp [reflect]; omega) rfl
  have preserves {p : Cell37} (hp : p ∈ S) : reflect p ∈ S :=
    invariant ▸ Finset.mem_image_of_mem _ hp
  let L := S.filter fun p => 2 * p.1 < right
  let R := S.filter fun p => right < 2 * p.1
  let C := S.filter fun p => 2 * p.1 = right
  have image : L.image reflect = R := by
    ext p
    constructor
    · intro hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hqS, hqL⟩ := Finset.mem_filter.mp hq
      apply Finset.mem_filter.mpr ⟨preserves hqS, ?_⟩
      dsimp [reflect]
      omega
    · intro hp
      obtain ⟨hpS, hpR⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_image.mpr ⟨reflect p, Finset.mem_filter.mpr ⟨preserves hpS, ?_⟩, twice p⟩
      dsimp [reflect]
      omega
  have equalCard : R.card = L.card := image ▸ Finset.card_image_of_injective _ twice.injective
  have halvesApart : Disjoint L R := Finset.disjoint_left.mpr fun p hl hr =>
    (Int.not_lt_of_ge (le_of_lt (Finset.mem_filter.mp hl).2)) (Finset.mem_filter.mp hr).2
  have axisApart : Disjoint (L ∪ R) C := by
    refine Finset.disjoint_left.mpr fun p hu hc => ?_
    have axis := (Finset.mem_filter.mp hc).2
    rcases Finset.mem_union.mp hu with hl | hr
    · have side := (Finset.mem_filter.mp hl).2
      omega
    · have side := (Finset.mem_filter.mp hr).2
      omega
  have partition : L ∪ R ∪ C = S := by
    ext p
    constructor
    · intro hp
      rcases Finset.mem_union.mp hp with inHalves | inAxis
      · rcases Finset.mem_union.mp inHalves with inLeft | inRight
        · exact (Finset.mem_filter.mp inLeft).1
        · exact (Finset.mem_filter.mp inRight).1
      · exact (Finset.mem_filter.mp inAxis).1
    · intro hp
      rcases lt_trichotomy (2 * p.1) right with less | same | greater
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, less⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, same⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, greater⟩))
  change S.card = 2 * L.card + C.card
  rw [← partition, Finset.card_union_of_disjoint axisApart,
    Finset.card_union_of_disjoint halvesApart, equalCard]
  omega

/-- A reflection across a line between two consecutive lattice columns
has no fixed cells and can only preserve a shape of even area. -/
theorem even_card_of_reflection_fixed {S : Shape37} {right top : ℤ}
    (h : Tight S right top) (invariant : norm37 (F37 S) = S)
    (betweenColumns : Odd right) : Even S.card := by
  obtain ⟨center, eq⟩ := betweenColumns
  have axisEmpty : (S.filter (fun p => 2 * p.1 = right)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have twice := (Finset.mem_filter.mp hp).2
    omega
  have count := card_of_reflection_fixed h invariant
  rw [axisEmpty, Finset.card_empty, add_zero] at count
  exact ⟨(S.filter (fun p => 2 * p.1 < right)).card, by omega⟩

end TightRectangleSymmetry

#print axioms TightRectangleSymmetry.normalized_reflection
#print axioms TightRectangleSymmetry.normalized_quarter_turn
#print axioms TightRectangleSymmetry.square_of_quarter_turn_fixed

#print axioms TightRectangleSymmetry.card_of_reflection_fixed
#print axioms TightRectangleSymmetry.even_card_of_reflection_fixed

#print axioms TightRectangleSymmetry.normalized_shape_has_tight_rectangle
