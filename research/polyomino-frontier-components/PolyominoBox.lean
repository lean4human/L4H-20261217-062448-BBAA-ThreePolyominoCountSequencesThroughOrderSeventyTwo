-- SPDX-License-Identifier: CC-BY-4.0
import Target
import Mathlib.Tactic

namespace PolyominoBox

private def fits (S : Shape37) (left right bottom top : ℤ) : Prop :=
  ∀ p ∈ S, left ≤ p.1 ∧ p.1 ≤ right ∧ bottom ≤ p.2 ∧ p.2 ≤ top

private def hasBox (S : Shape37) : Prop :=
  ∃ left right bottom top : ℤ, fits S left right bottom top ∧
    right - left + (top - bottom) + 1 ≤ (S.card : ℤ)

private theorem add_neighbor {S : Shape37} {x y : Cell37} (inside : x ∈ S)
    (outside : y ∉ S) (neighbor : y ∈ near37 x) (box : hasBox S) :
    hasBox (insert y S) := by
  obtain ⟨left, right, bottom, top, fitsBefore, budget⟩ := box
  obtain ⟨hx1, hx2, hy1, hy2⟩ := fitsBefore x inside
  refine ⟨min left y.1, max right y.1, min bottom y.2, max top y.2, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | old
    · exact ⟨min_le_right _ _, le_max_right _ _, min_le_right _ _, le_max_right _ _⟩
    · obtain ⟨a, b, c, d⟩ := fitsBefore p old
      exact ⟨(min_le_left _ _).trans a, b.trans (le_max_left _ _),
        (min_le_left _ _).trans c, d.trans (le_max_left _ _)⟩
  · rw [Finset.card_insert_of_notMem outside, Nat.cast_add, Nat.cast_one]
    simp only [near37, Finset.mem_insert, Finset.mem_singleton] at neighbor
    rcases neighbor with rfl | rfl | rfl | rfl <;> dsimp <;> omega

private theorem grow_to_box {S : Shape37} {r : Cell37} (linked : linked37 r S)
    (missing : ℕ) (A : Shape37) (included : A ⊆ S) (root : r ∈ A)
    (difference : S.card - A.card = missing) (box : hasBox A) : hasBox S := by
  induction missing generalizing A with
  | zero =>
    have size : A.card = S.card := by
      have := Finset.card_le_card included
      omega
    exact (Finset.eq_of_subset_of_card_le included size.ge) ▸ box
  | succ n ih =>
    have notSubset : ¬ S ⊆ A := by
      intro h
      have := Finset.card_le_card h
      omega
    obtain ⟨y, hy, hyA⟩ : ∃ y ∈ S, y ∉ A := by
      by_contra! h
      exact notSubset h
    obtain ⟨x, _, hxA, z, hz, hzA, adjacent⟩ := linked.2 A root ⟨y, hy, hyA⟩
    refine ih (insert z A) (Finset.insert_subset hz included) (Finset.mem_insert_of_mem root)
      ?_ (add_neighbor hxA hzA adjacent box)
    rw [Finset.card_insert_of_notMem hzA]
    omega

/-- A connected shape lies in a rectangle whose width plus height minus
one is at most the number of occupied cells. -/
theorem linked_rectangle {S : Shape37} {r : Cell37} (linked : linked37 r S) :
    ∃ left right bottom top : ℤ,
      (∀ p ∈ S, left ≤ p.1 ∧ p.1 ≤ right ∧ bottom ≤ p.2 ∧ p.2 ≤ top) ∧
      right - left + (top - bottom) + 1 ≤ (S.card : ℤ) := by
  refine grow_to_box linked (S.card - 1) {r} (Finset.singleton_subset_iff.mpr linked.1)
    (Finset.mem_singleton_self r) (by simp) ?_
  exact ⟨r.1, r.1, r.2, r.2, by simp [fits], by simp⟩


/-- The normalized shape meets all four sides of its tight rectangle
and the rectangle satisfies the scan's width-height budget. -/
theorem normalized_tight_rectangle {S : Shape37} {r : Cell37} (linked : linked37 r S) :
    ∃ right top : ℤ,
      (∀ p ∈ norm37 S, 0 ≤ p.1 ∧ p.1 ≤ right ∧ 0 ≤ p.2 ∧ p.2 ≤ top) ∧
      (∃ p ∈ norm37 S, p.1 = 0) ∧ (∃ p ∈ norm37 S, p.1 = right) ∧
      (∃ p ∈ norm37 S, p.2 = 0) ∧ (∃ p ∈ norm37 S, p.2 = top) ∧
      right + top + 1 ≤ (S.card : ℤ) := by
  have occupied : S.Nonempty := ⟨r, linked.1⟩
  let axes (coordinate : Cell37 → ℤ) := S.image coordinate
  have axisOccupied (coordinate : Cell37 → ℤ) : (axes coordinate).Nonempty :=
    occupied.image coordinate
  let lower (coordinate : Cell37 → ℤ) := (axes coordinate).min' (axisOccupied coordinate)
  let upper (coordinate : Cell37 → ℤ) := (axes coordinate).max' (axisOccupied coordinate)
  have lowerCell (coordinate : Cell37 → ℤ) :
      ∃ p ∈ S, coordinate p = lower coordinate :=
    Finset.mem_image.mp (Finset.min'_mem _ _)
  have upperCell (coordinate : Cell37 → ℤ) :
      ∃ p ∈ S, coordinate p = upper coordinate :=
    Finset.mem_image.mp (Finset.max'_mem _ _)
  have lower_le (coordinate : Cell37 → ℤ) {p : Cell37} (member : p ∈ S) :
      lower coordinate ≤ coordinate p :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ member)
  have le_upper (coordinate : Cell37 → ℤ) {p : Cell37} (member : p ∈ S) :
      coordinate p ≤ upper coordinate :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ member)
  have image : norm37 S =
      S.image (fun p => (p.1 - lower Prod.fst, p.2 - lower Prod.snd)) := by
    unfold norm37 translate37 offset37
    have lowEq (c : Cell37 → ℤ) : low37 c S = lower c := dite_eq_left occupied
    simp only [lowEq]
    congr 1
  obtain ⟨left, right, bottom, top, covers, budget⟩ := linked_rectangle linked
  obtain ⟨pL, pLS, pLx⟩ := lowerCell Prod.fst
  obtain ⟨pR, pRS, pRx⟩ := upperCell Prod.fst
  obtain ⟨pB, pBS, pBy⟩ := lowerCell Prod.snd
  obtain ⟨pT, pTS, pTy⟩ := upperCell Prod.snd
  rw [image]
  refine ⟨upper Prod.fst - lower Prod.fst, upper Prod.snd - lower Prod.snd,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p member
    obtain ⟨q, qS, rfl⟩ := Finset.mem_image.mp member
    have := lower_le Prod.fst qS
    have := le_upper Prod.fst qS
    have := lower_le Prod.snd qS
    have := le_upper Prod.snd qS
    dsimp only
    omega
  · exact ⟨_, Finset.mem_image_of_mem _ pLS, by dsimp only; rw [pLx, sub_self]⟩
  · exact ⟨_, Finset.mem_image_of_mem _ pRS, by dsimp only; rw [pRx]⟩
  · exact ⟨_, Finset.mem_image_of_mem _ pBS, by dsimp only; rw [pBy, sub_self]⟩
  · exact ⟨_, Finset.mem_image_of_mem _ pTS, by dsimp only; rw [pTy]⟩
  · have a := (covers pL pLS).1
    have b := (covers pR pRS).2.1
    have c := (covers pB pBS).2.2.1
    have d := (covers pT pTS).2.2.2
    omega

end PolyominoBox

#print axioms PolyominoBox.linked_rectangle
#print axioms PolyominoBox.normalized_tight_rectangle
