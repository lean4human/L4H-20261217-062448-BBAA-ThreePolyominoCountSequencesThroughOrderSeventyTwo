import Mathlib

open scoped BigOperators

/-- Counting by frontier state retains the multiplicity of every concrete
history. The decision remains part of each counted pair, including when two
different decisions from one state give the same successor. -/
theorem frontier_transition_multiplicity {Prefix State Choice : Type*}
    [DecidableEq State] (prefixes : Finset Prefix) (choices : Finset Choice)
    (stateOf : Prefix → State) (next : State → Choice → Option State)
    (target : State) :
    ((prefixes ×ˢ choices).filter
      (fun p => next (stateOf p.1) p.2 = some target)).card =
    ∑ state ∈ prefixes.image stateOf,
      (prefixes.filter (fun p => stateOf p = state)).card *
        (choices.filter (fun c => next state c = some target)).card := by
  classical
  let weight (history : Prefix) := (choices.filter (fun c =>
    next (stateOf history) c = some target)).card
  calc
    _ = ∑ history ∈ prefixes, weight history := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product, weight]
    _ = ∑ state ∈ prefixes.image stateOf,
        ∑ history ∈ prefixes with stateOf history = state, weight history :=
      (Finset.sum_fiberwise_of_maps_to
        (fun p hp => Finset.mem_image_of_mem stateOf hp) weight).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro state _
      rw [Finset.card_eq_sum_ones (s := prefixes.filter _), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro history hp
      have hs := (Finset.mem_filter.mp hp).2
      simp [weight, hs]

#print axioms frontier_transition_multiplicity
