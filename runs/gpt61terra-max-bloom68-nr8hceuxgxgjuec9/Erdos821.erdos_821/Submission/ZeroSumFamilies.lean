import Mathlib

/-!
# Zero-sum subset families for inverse totients

The zero-sum property appears as an explicitly quantified finite hypothesis;
the bounds and the greedy deletion are proved here.  A Davenport-constant
estimate supplies this hypothesis in the mathematical argument in
`Research/Erdos821.md`.  No shifted-prime endpoint is asserted in this file.
-/

namespace Erdos821ZeroSum
open Finset

/-- If every set larger than `D` contains a nonempty zero-sum subset,
then any set contains a zero-sum subset whose complement has size at most `D`.
The hypothesis is finite and can be supplied, for example, by a Davenport
constant estimate. -/
theorem large_zero_sum_subset {α G : Type*} [DecidableEq α] [AddCommMonoid G]
    (w : α → G) (D : ℕ)
    (hzero : ∀ T : Finset α, D < T.card →
      ∃ U : Finset α, U ⊆ T ∧ U.Nonempty ∧ (∑ u ∈ U, w u) = 0)
    (S : Finset α) :
    ∃ U : Finset α, U ⊆ S ∧ (S \ U).card ≤ D ∧ (∑ u ∈ U, w u) = 0 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.card ≤ D
    · refine ⟨∅, by simp, ?_, by simp⟩
      simpa using hs
    · have hs' : D < S.card := by omega
      obtain ⟨A, hAS, hAne, hAz⟩ := hzero S hs'
      have hlt : S \ A ⊂ S := Finset.sdiff_ssubset hAS hAne
      obtain ⟨U, hU, hrem, hUz⟩ := ih (S \ A) hlt
      have hUS : U ⊆ S := hU.trans Finset.sdiff_subset
      have hdisj : Disjoint A U := by
        apply Finset.disjoint_left.mpr
        intro z hzA hzU
        have hz := Finset.mem_sdiff.mp (hU hzU)
        exact hz.2 hzA
      refine ⟨A ∪ U, Finset.union_subset hAS hUS, ?_, ?_⟩
      · have heq : S \ (A ∪ U) = (S \ A) \ U := by
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_union]
          tauto
        rw [heq]
        exact hrem
      · rw [Finset.sum_union hdisj, hAz, hUz, add_zero]


/-- Zero-sum subsets close in size to a `k`-subset. -/
noncomputable def zeroSumSelections {α G : Type*} [DecidableEq α] [AddCommMonoid G]
    (P : Finset α) (w : α → G) (D k : ℕ) : Finset (Finset α) := by
  classical
  exact P.powerset.filter fun U => U.card ≤ k ∧ k ≤ U.card + D ∧ (∑ u ∈ U, w u) = 0

/-- Possible small leftovers. -/
noncomputable def smallLeftovers {α : Type*} [DecidableEq α]
    (P : Finset α) (D : ℕ) : Finset (Finset α) :=
  P.powerset.filter fun U => U.card ≤ D

/-- The exact finite counting inequality used in the zero-sum construction:
every `k`-subset is the union of a zero-sum selection and a leftover of size
at most `D`. -/
theorem count_large_zero_sum_selections {α G : Type*} [DecidableEq α] [AddCommMonoid G]
    (w : α → G) (D : ℕ)
    (hzero : ∀ T : Finset α, D < T.card →
      ∃ U : Finset α, U ⊆ T ∧ U.Nonempty ∧ (∑ u ∈ U, w u) = 0)
    (P : Finset α) (k : ℕ) :
    P.card.choose k ≤ (zeroSumSelections P w D k).card * (smallLeftovers P D).card := by
  classical
  let Z := zeroSumSelections P w D k
  let R := smallLeftovers P D
  have hcover : P.powersetCard k ⊆ (Z.product R).image (fun uv => uv.1 ∪ uv.2) := by
    intro T hT
    obtain ⟨hTP, hTk⟩ := Finset.mem_powersetCard.mp hT
    obtain ⟨U, hUT, hrem, hUz⟩ := large_zero_sum_subset w D hzero T
    have hcard : (T \ U).card + U.card = T.card := by
      have h := Finset.card_sdiff_add_card T U
      rwa [Finset.union_eq_left.mpr hUT] at h
    have hUk : U.card ≤ k := by
      calc
        U.card ≤ T.card := Finset.card_le_card hUT
        _ = k := hTk
    have hkUD : k ≤ U.card + D := by omega
    have hUZ : U ∈ Z := by
      dsimp [Z, zeroSumSelections]
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hUT.trans hTP), hUk, hkUD, hUz⟩
    have hR : T \ U ∈ R := by
      dsimp [R, smallLeftovers]
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hTP), hrem⟩
    apply Finset.mem_image.mpr
    refine ⟨(U, T \ U), Finset.mem_product.mpr ⟨hUZ, hR⟩, ?_⟩
    exact Finset.union_sdiff_of_subset hUT
  calc
    P.card.choose k = (P.powersetCard k).card := (Finset.card_powersetCard k P).symm
    _ ≤ ((Z.product R).image (fun uv => uv.1 ∪ uv.2)).card := Finset.card_le_card hcover
    _ ≤ (Z.product R).card := Finset.card_image_le
    _ = Z.card * R.card := Finset.card_product Z R

/-- The leftover capacity is exactly the displayed binomial sum. -/
theorem smallLeftovers_card {α : Type*} [DecidableEq α] (P : Finset α) (D : ℕ) :
    (smallLeftovers P D).card = ∑ j ∈ Finset.range (D + 1), P.card.choose j := by
  classical
  let R := smallLeftovers P D
  have hf : ∀ U ∈ R, U.card ∈ Finset.range (D + 1) := by
    intro U hU
    have hle : U.card ≤ D := (Finset.mem_filter.mp hU).2
    exact Finset.mem_range.mpr (by omega)
  calc
    (smallLeftovers P D).card = ∑ j ∈ Finset.range (D + 1),
        (R.filter (fun U => U.card = j)).card :=
      Finset.card_eq_sum_card_fiberwise hf
    _ = ∑ j ∈ Finset.range (D + 1), P.card.choose j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjD : j ≤ D := by have h := Finset.mem_range.mp hj; omega
      have heq : (R.filter (fun U => U.card = j)) = P.powersetCard j := by
        ext U
        simp only [R, smallLeftovers, Finset.mem_filter, Finset.mem_powerset,
          Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨hUP, _⟩, hcard⟩
          exact ⟨hUP, hcard⟩
        · rintro ⟨hUP, hcard⟩
          exact ⟨⟨hUP, by omega⟩, hcard⟩
      rw [heq, Finset.card_powersetCard]

/-- The counting inequality with the leftover capacity expanded as a
binomial sum. -/
theorem count_large_zero_sum_binomial {α G : Type*} [DecidableEq α] [AddCommMonoid G]
    (w : α → G) (D : ℕ)
    (hzero : ∀ T : Finset α, D < T.card →
      ∃ U : Finset α, U ⊆ T ∧ U.Nonempty ∧ (∑ u ∈ U, w u) = 0)
    (P : Finset α) (k : ℕ) :
    P.card.choose k ≤ (zeroSumSelections P w D k).card *
      (∑ j ∈ Finset.range (D + 1), P.card.choose j) := by
  simpa only [smallLeftovers_card] using count_large_zero_sum_selections w D hzero P k

#print axioms Erdos821ZeroSum.count_large_zero_sum_binomial
#print axioms Erdos821ZeroSum.smallLeftovers_card
#print axioms Erdos821ZeroSum.count_large_zero_sum_selections
#print axioms Erdos821ZeroSum.large_zero_sum_subset
end Erdos821ZeroSum
