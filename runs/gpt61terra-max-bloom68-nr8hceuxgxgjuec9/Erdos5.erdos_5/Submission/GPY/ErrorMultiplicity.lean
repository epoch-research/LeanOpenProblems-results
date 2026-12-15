import Submission.GPY.WeightedErrors
import Submission.GPY.RootBounds

/-!
# Squarefree GPY error multiplicities

This module bounds the exact lcm multiplicity from `GPY.WeightedErrors`.
For a squarefree modulus there are at most `3^ω(q)` pairs of divisors
with that lcm, and there are at most `|S|^ω(q)` reduced roots.  Combining
these gives the familiar `(3|S|)^ω(q)` factor from the GPY error bound.

This is a finite combinatorial estimate, not a Bombieri–Vinogradov theorem.
-/

open Finset
open scoped BigOperators ArithmeticFunction.omega ArithmeticFunction.Moebius

namespace GPY.ErrorMultiplicity

open GPY.DivisorExpansion GPY.WeightedErrors GPY.RootBounds

/-- The truncated divisor pairs having a prescribed lcm. -/
noncomputable def lcmPairs (R q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R)).filter (fun de => Nat.lcm de.1 de.2 = q)

/-- Truncation cannot increase the `3^ω(q)` exact count of lcm pairs. -/
theorem card_lcmPairs_le (R q : ℕ) (hq : Squarefree q) :
    (lcmPairs R q).card ≤ 3 ^ ω q := by
  classical
  have hsub : lcmPairs R q ⊆
      ((q.divisors ×ˢ q.divisors).filter (fun de => Nat.lcm de.1 de.2 = q)) := by
    intro de hde
    have hp := Finset.mem_filter.mp hde
    apply Finset.mem_filter.mpr
    refine ⟨?_, hp.2⟩
    apply Finset.mem_product.mpr
    constructor
    · apply Nat.mem_divisors.mpr
      exact ⟨hp.2 ▸ Nat.dvd_lcm_left de.1 de.2, hq.ne_zero⟩
    · apply Nat.mem_divisors.mpr
      exact ⟨hp.2 ▸ Nat.dvd_lcm_right de.1 de.2, hq.ne_zero⟩
  exact (Finset.card_le_card hsub).trans_eq (Nat.card_pair_lcm_eq hq)

/-- The lcm of squarefree naturals is squarefree, without assuming the two
naturals coprime. -/
theorem squarefree_lcm {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) :
    Squarefree (Nat.lcm d e) := by
  apply (Nat.squarefree_iff_factorization_le_one (Nat.lcm_ne_zero hd.ne_zero he.ne_zero)).2
  intro p
  rw [Nat.factorization_lcm hd.ne_zero he.ne_zero, Finsupp.sup_apply]
  exact sup_le ((Nat.squarefree_iff_factorization_le_one hd.ne_zero).1 hd p)
    ((Nat.squarefree_iff_factorization_le_one he.ne_zero).1 he p)

/-- If the coefficients vanish off squarefree integers, the lcm-weight
vanishes at every non-squarefree modulus. -/
theorem lcmWeight_eq_zero_of_not_squarefree (R h q : ℕ) (S : Finset ℕ)
    (w : ℕ → ℝ) (hsupp : ∀ d, ¬ Squarefree d → w d = 0)
    (hq : ¬ Squarefree q) : lcmWeight R h S w q = 0 := by
  classical
  unfold lcmWeight
  apply Finset.sum_eq_zero
  intro d hd
  apply Finset.sum_eq_zero
  intro e he
  split_ifs with hde
  · by_cases hds : Squarefree d
    · have hes : ¬ Squarefree e := by
        intro hes
        apply hq
        simpa only [hde] using squarefree_lcm hds hes
      simp [hsupp e hes]
    · simp [hsupp d hds]
  · rfl

/-- For a squarefree modulus, bounded coefficients give a pointwise lcm
weight bounded by `B² (3|S|)^ω(q)`. -/
theorem lcmWeight_squarefree_le (R h q : ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hw : ∀ d ∈ Finset.Icc 1 R, |w d| ≤ B)
    (hq : Squarefree q) :
    lcmWeight R h S w q ≤ B ^ 2 * (((3 * S.card) ^ ω q : ℕ) : ℝ) := by
  classical
  have hsum : lcmWeight R h S w q ≤
      ∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
        if Nat.lcm d e = q then B ^ 2 * ((reducedRoots q S h).card : ℝ) else 0 := by
    unfold lcmWeight
    apply Finset.sum_le_sum
    intro d hd
    apply Finset.sum_le_sum
    intro e he
    split_ifs with hde
    · have hm : |w d * w e| ≤ B ^ 2 := by
        rw [abs_mul, pow_two]
        exact mul_le_mul (hw d hd) (hw e he) (abs_nonneg _) hB
      exact mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)
    · exact le_rfl
  have hcount :
      (∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
        if Nat.lcm d e = q then B ^ 2 * ((reducedRoots q S h).card : ℝ) else 0) =
        ((lcmPairs R q).card : ℝ) * (B ^ 2 * ((reducedRoots q S h).card : ℝ)) := by
    calc
      _ = ∑ de ∈ ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R)),
          if Nat.lcm de.1 de.2 = q then B ^ 2 * ((reducedRoots q S h).card : ℝ) else 0 := by
        rw [Finset.sum_product]
      _ = ∑ _de ∈ lcmPairs R q, B ^ 2 * ((reducedRoots q S h).card : ℝ) := by
        rw [lcmPairs, Finset.sum_filter]
      _ = _ := by simp
  have hc : ((lcmPairs R q).card : ℝ) ≤ (3 : ℝ) ^ ω q := by
    exact_mod_cast card_lcmPairs_le R q hq
  have hr : ((reducedRoots q S h).card : ℝ) ≤ (S.card : ℝ) ^ ω q := by
    exact_mod_cast card_reducedRoots_squarefree_le q h hq S
  have hcr : ((lcmPairs R q).card : ℝ) * ((reducedRoots q S h).card : ℝ) ≤
      (3 : ℝ) ^ ω q * (S.card : ℝ) ^ ω q :=
    mul_le_mul hc hr (Nat.cast_nonneg _) (by positivity)
  calc
    _ ≤ _ := hsum
    _ = B ^ 2 * (((lcmPairs R q).card : ℝ) * ((reducedRoots q S h).card : ℝ)) := by
      rw [hcount]
      ring
    _ ≤ B ^ 2 * ((3 : ℝ) ^ ω q * (S.card : ℝ) ^ ω q) :=
      mul_le_mul_of_nonneg_left hcr (sq_nonneg B)
    _ = _ := by simp [Nat.cast_pow, Nat.cast_mul, mul_pow]

/-- The bound for all moduli, using squarefree support of the coefficients. -/
theorem lcmWeight_le (R h q : ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hw : ∀ d ∈ Finset.Icc 1 R, |w d| ≤ B)
    (hsupp : ∀ d, ¬ Squarefree d → w d = 0) :
    lcmWeight R h S w q ≤ B ^ 2 * (((3 * S.card) ^ ω q : ℕ) : ℝ) := by
  by_cases hq : Squarefree q
  · exact lcmWeight_squarefree_le R h q S w B hB hw hq
  · rw [lcmWeight_eq_zero_of_not_squarefree R h q S w hsupp hq]
    positivity

/-- GPY's coefficient is supported on squarefree divisors because of Möbius. -/
theorem gpyCoefficient_squarefree_support (R ell : ℕ) (S : Finset ℕ)
    (d : ℕ) (hd : ¬ Squarefree d) : gpyCoefficient R ell S d = 0 := by
  simp [gpyCoefficient, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd]

#print axioms card_lcmPairs_le
#print axioms squarefree_lcm
#print axioms lcmWeight_eq_zero_of_not_squarefree
#print axioms lcmWeight_squarefree_le
#print axioms lcmWeight_le
#print axioms gpyCoefficient_squarefree_support

end GPY.ErrorMultiplicity
