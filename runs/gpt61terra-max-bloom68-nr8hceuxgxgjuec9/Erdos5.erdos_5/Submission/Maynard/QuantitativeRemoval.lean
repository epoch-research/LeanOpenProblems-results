import Submission.Maynard.WeightedRemoval

/-!
# Quantitative finite deletion of outside-prime events

The union-bound deletion used for Pintz's argument retains at least the pair
weight minus the total outside-prime weight.  This module records that
quantitative inequality and places the retained mass on translations with
actually consecutive prime tuple entries.  It is purely finite and does not
assert the analytic budget.
-/

open Finset Set
open scoped BigOperators

namespace Maynard.QuantitativeRemoval

open Maynard.MultiSieve Maynard.WeightedSupply Maynard.WeightedRemoval Maynard.CleanTuples

/-- Elements avoiding all events in a finite family. -/
noncomputable def avoiding {α ι : Type*} (A : Finset α) (B : Finset ι)
    (bad : ι → α → Prop) : Finset α := by
  classical
  exact A.filter (fun x => ∀ i ∈ B, ¬ bad i x)

/-- The weight of the retained elements is at least total weight minus the
sum of the weights of the bad events. -/
theorem sum_avoiding_lower {α ι : Type*} (A : Finset α) (B : Finset ι)
    (w : α → ℝ) (bad : ι → α → Prop) [∀ i, DecidablePred (bad i)]
    (hw : ∀ x ∈ A, 0 ≤ w x) :
    (∑ x ∈ A, w x) - (∑ i ∈ B, ∑ x ∈ A.filter (bad i), w x) ≤
      ∑ x ∈ avoiding A B bad, w x := by
  classical
  have hpoint (x : α) (hx : x ∈ A) :
      w x ≤ (if ∀ i ∈ B, ¬ bad i x then w x else 0) +
        ∑ i ∈ B, if bad i x then w x else 0 := by
    by_cases hc : ∀ i ∈ B, ¬ bad i x
    · rw [if_pos hc]
      have hz : 0 ≤ ∑ i ∈ B, if bad i x then w x else 0 := by
        apply Finset.sum_nonneg
        intro i hi
        split_ifs <;> simp_all
      linarith
    · rw [if_neg hc, zero_add]
      push Not at hc
      obtain ⟨i, hi, hbad⟩ := hc
      have hs := Finset.single_le_sum (s := B)
        (f := fun j => if bad j x then w x else 0)
        (fun j hj => by split_ifs; exact hw x hx; exact le_rfl) hi
      simpa only [if_pos hbad] using hs
  have hsum := Finset.sum_le_sum hpoint
  have hclean : (∑ x ∈ A, if ∀ i ∈ B, ¬ bad i x then w x else 0) =
      ∑ x ∈ avoiding A B bad, w x := by
    simp only [avoiding, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hc : ∀ i ∈ B, ¬ bad i x <;> simp [hc]
  have hbad : (∑ x ∈ A, ∑ i ∈ B, if bad i x then w x else 0) =
      ∑ i ∈ B, ∑ x ∈ A.filter (bad i), w x := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_filter]
  rw [Finset.sum_add_distrib, hclean, hbad] at hsum
  linarith

/-- A translation has two tuple entries that are consecutive among all primes. -/
def HasConsecutiveEntry {k : ℕ} (h : Fin k → ℕ) (n : ℕ) : Prop :=
  ∃ i j : Fin k, h i < h j ∧ (n + h i).Prime ∧ (n + h j).Prime ∧
    ∀ r : ℕ, n + h i < r → r < n + h j → ¬ r.Prime

/-- The finite set of translations with globally consecutive prime tuple entries. -/
noncomputable def consecutiveBases {k : ℕ} (A : Finset ℕ)
    (h : Fin k → ℕ) : Finset ℕ := by
  classical
  exact A.filter (HasConsecutiveEntry h)

/-- Finite quantitative deletion: the total weight of consecutive-entry
translations is at least the pair weight less the summed outside weight. -/
theorem consecutive_weight_ge_pair_sub_outside {k : ℕ}
    (A : Finset ℕ) (L : ℕ) (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ)
    (hinj : Function.Injective h) (hbound : ∀ i, h i ≤ L) :
    pairWeight A D coeff h - outsideWeight A L D coeff h ≤
      ∑ n ∈ consecutiveBases A h, sieveWeight D coeff h n := by
  classical
  let H := Finset.univ.image h
  let P := A.filter (fun n => 1 < (Finset.univ.filter
    (fun i : Fin k => (n + h i).Prime)).card)
  let B := Finset.range (L + 1) \ H
  let w : ℕ → ℝ := sieveWeight D coeff h
  let bad : ℕ → ℕ → Prop := fun s n => (n + s).Prime
  have hw : ∀ n ∈ P, 0 ≤ w n := fun n hn => sieveWeight_nonneg D coeff h n
  have hdelete := sum_avoiding_lower P B w bad hw
  have hbadle : (∑ s ∈ B, ∑ n ∈ P.filter (bad s), w n) ≤
      outsideWeight A L D coeff h := by
    unfold outsideWeight
    apply Finset.sum_le_sum
    intro s hs
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      have hn' := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn'.1).1, hn'.2⟩
    · intro n hn hnot
      exact sieveWeight_nonneg D coeff h n
  have hsub : avoiding P B bad ⊆ consecutiveBases A h := by
    intro n hn
    have hn' : n ∈ P ∧ ∀ s ∈ B, ¬ bad s n := by
      simpa only [avoiding, Finset.mem_filter] using hn
    have hnP := Finset.mem_filter.mp hn'.1
    have hncount : 2 ≤ (primeShifts H n).card := by
      rw [primeShifts_card_eq h hinj n]
      omega
    have hH : ∀ s ∈ H, s ≤ L := by
      intro s hs
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
      exact hbound i
    have houtside : ∀ s : ℕ, s ≤ L → (n + s).Prime → s ∈ H := by
      intro s hs hp
      by_contra hnot
      have hsB : s ∈ B := Finset.mem_sdiff.mpr
        ⟨Finset.mem_range.mpr (by omega), hnot⟩
      exact hn'.2 s hsB hp
    obtain ⟨x, hx, y, hy, hxy, hpx, hpy, hvoid⟩ :=
      clean_pair_of_two_prime_shifts H n L hH hncount houtside
    obtain ⟨i, hi, hxi⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, hyj⟩ := Finset.mem_image.mp hy
    apply Finset.mem_filter.mpr
    refine ⟨hnP.1, i, j, ?_, ?_, ?_, ?_⟩
    · simpa only [hxi, hyj] using hxy
    · simpa only [hxi] using hpx
    · simpa only [hyj] using hpy
    · simpa only [hxi, hyj] using hvoid
  have hcleanle : (∑ n ∈ avoiding P B bad, w n) ≤
      ∑ n ∈ consecutiveBases A h, w n := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro n hn hnot
    exact sieveWeight_nonneg D coeff h n
  change (∑ n ∈ P, w n) - outsideWeight A L D coeff h ≤ _
  linarith

#print axioms sum_avoiding_lower
#print axioms consecutive_weight_ge_pair_sub_outside

end Maynard.QuantitativeRemoval
