import Submission.Maynard.WeightedSupply
import Submission.Maynard.CleanTuples

/-!
# Weighted removal of outside primes

This is a finite union-bound argument for arbitrary nonnegative weights.  It
shows that a strict excess of the weight of two-prime tuple translations over
the summed weight of outside-prime events forces consecutive prime endpoints
inside the tuple.  No analytic outside-prime estimate is asserted here.
-/

open Finset Set
open scoped BigOperators

namespace Maynard.WeightedRemoval

open Maynard.MultiSieve Maynard.WeightedSupply Maynard.CleanTuples

/-- Finite weighted union bound in its strict-budget form. -/
theorem exists_avoiding_bad_of_weight_budget {α ι : Type*} [DecidableEq α]
    (A : Finset α) (B : Finset ι) (w : α → ℝ) (bad : ι → α → Prop)
    [∀ i, DecidablePred (bad i)] (hw : ∀ x ∈ A, 0 ≤ w x)
    (hbudget : (∑ i ∈ B, ∑ x ∈ A.filter (bad i), w x) < ∑ x ∈ A, w x) :
    ∃ x ∈ A, 0 < w x ∧ ∀ i ∈ B, ¬ bad i x := by
  classical
  by_contra hnone
  have hpoint (x : α) (hx : x ∈ A) :
      w x ≤ ∑ i ∈ B, if bad i x then w x else 0 := by
    by_cases hclean : ∀ i ∈ B, ¬ bad i x
    · have hzero : w x = 0 := by
        by_contra hn
        have hpos : 0 < w x := lt_of_le_of_ne (hw x hx) (Ne.symm hn)
        exact hnone ⟨x, hx, hpos, hclean⟩
      rw [hzero]
      apply Finset.sum_nonneg
      intro i hi
      split_ifs <;> positivity
    · push Not at hclean
      obtain ⟨i, hi, hbad⟩ := hclean
      have hsingle := Finset.single_le_sum (s := B)
        (f := fun j => if bad j x then w x else 0)
        (fun j hj => by split_ifs; exact hw x hx; exact le_rfl) hi
      simpa only [if_pos hbad] using hsingle
  have hsum := Finset.sum_le_sum hpoint
  have hswap : (∑ x ∈ A, ∑ i ∈ B, if bad i x then w x else 0) =
      ∑ i ∈ B, ∑ x ∈ A.filter (bad i), w x := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_filter]
  rw [hswap] at hsum
  exact (not_lt_of_ge hsum) hbudget

/-- Total weight of outside-prime events, counting a translation once for
each outside prime in the window. -/
noncomputable def outsideWeight {k : ℕ} (A : Finset ℕ) (L : ℕ)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ)
    (h : Fin k → ℕ) : ℝ :=
  ∑ s ∈ Finset.range (L + 1) \ Finset.univ.image h,
    ∑ n ∈ A.filter (fun n => (n + s).Prime), sieveWeight D coeff h n

/-- For an injective tuple, the prime shifts and prime coordinates have the
same cardinality. -/
theorem primeShifts_card_eq {k : ℕ} (h : Fin k → ℕ)
    (hinj : Function.Injective h) (n : ℕ) :
    (primeShifts (Finset.univ.image h) n).card =
      (Finset.univ.filter (fun i : Fin k => (n + h i).Prime)).card := by
  classical
  unfold primeShifts
  rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]

/-- If outside-prime events cost less weight than the pair translations,
there is a translation with two globally consecutive prime tuple values. -/
theorem consecutive_of_weight_budget {k : ℕ} (A : Finset ℕ) (L : ℕ)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ)
    (h : Fin k → ℕ) (hinj : Function.Injective h) (hbound : ∀ i, h i ≤ L)
    (hbudget : outsideWeight A L D coeff h < pairWeight A D coeff h) :
    ∃ n ∈ A, ∃ i j : Fin k, h i < h j ∧
      (n + h i).Prime ∧ (n + h j).Prime ∧
      ∀ r : ℕ, n + h i < r → r < n + h j → ¬ r.Prime := by
  classical
  let H := Finset.univ.image h
  let P := A.filter (fun n => 1 < (Finset.univ.filter
    (fun i : Fin k => (n + h i).Prime)).card)
  let B := Finset.range (L + 1) \ H
  let w : ℕ → ℝ := sieveWeight D coeff h
  have hw : ∀ n ∈ P, 0 ≤ w n := fun n hn => sieveWeight_nonneg D coeff h n
  have hbadle : (∑ s ∈ B, ∑ n ∈ P.filter (fun n => (n + s).Prime), w n) ≤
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
  have hpair : (∑ n ∈ P, w n) = pairWeight A D coeff h := rfl
  have hmargin : (∑ s ∈ B, ∑ n ∈ P.filter (fun n => (n + s).Prime), w n) <
      ∑ n ∈ P, w n := by
    rw [hpair]
    exact hbadle.trans_lt hbudget
  obtain ⟨n, hnP, hnweight, hnclean⟩ := exists_avoiding_bad_of_weight_budget P B w
    (fun s n => (n + s).Prime) hw hmargin
  have hnA : n ∈ A := (Finset.mem_filter.mp hnP).1
  have hncount : 2 ≤ (primeShifts H n).card := by
    rw [primeShifts_card_eq h hinj n]
    have hc := (Finset.mem_filter.mp hnP).2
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
    exact hnclean s hsB hp
  obtain ⟨x, hx, y, hy, hxy, hpx, hpy, hvoid⟩ :=
    clean_pair_of_two_prime_shifts H n L hH hncount houtside
  obtain ⟨i, hi, hxi⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, hyj⟩ := Finset.mem_image.mp hy
  refine ⟨n, hnA, i, j, ?_, ?_, ?_, ?_⟩
  · simpa only [hxi, hyj] using hxy
  · simpa only [hxi] using hpx
  · simpa only [hyj] using hpy
  · simpa only [hxi, hyj] using hvoid

#print axioms exists_avoiding_bad_of_weight_budget
#print axioms primeShifts_card_eq
#print axioms consecutive_of_weight_budget

end Maynard.WeightedRemoval
