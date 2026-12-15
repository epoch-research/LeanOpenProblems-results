import Submission.Erdos975PrimeIntervals975

/-!
# Weighted subsets of a logarithmic prime band

The sharp Erdos argument encounters distinct primes in an interval `[y,y²]`.
The reciprocal sum in this interval is at most four.  Expanding a product of
`1 + t*w(p)` and bounding it by an exponential gives a superexponential
bound for the weighted contribution of every fixed number of distinct primes.
This is a reusable analytic component; it does not supply the separate
smooth-divisor/pigeonhole decomposition.
-/

open Finset
namespace Erdos975PrimeBandSieve975

open Erdos975PrimeIntervals975

/-- The `k`th elementary symmetric sum of the weights on a finite set. -/
noncomputable def subsetWeightMass {ι : Type*} (s : Finset ι) (w : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ s.powersetCard k, ∏ i ∈ t, w i

/-- The generating product of nonnegative weights dominates every fixed
cardinality coefficient, and is at most the exponential of its first moment. -/
theorem subset_mass_mul_pow_le_exp {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (k : ℕ) (t : ℝ) (ht : 0 ≤ t) (hw : ∀ i ∈ s, 0 ≤ w i) :
    t ^ k * subsetWeightMass s w k ≤ Real.exp (t * ∑ i ∈ s, w i) := by
  classical
  have hsub : s.powersetCard k ⊆ s.powerset := by
    intro u hu
    exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hu).1
  calc
    t ^ k * subsetWeightMass s w k =
        ∑ u ∈ s.powersetCard k, ∏ i ∈ u, (t * w i) := by
      unfold subsetWeightMass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hu).2]
    _ ≤ ∑ u ∈ s.powerset, ∏ i ∈ u, (t * w i) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro u hu _
      apply Finset.prod_nonneg
      intro i hi
      exact mul_nonneg ht (hw i ((Finset.mem_powerset.mp hu) hi))
    _ = ∏ i ∈ s, (1 + t * w i) := (Finset.prod_one_add s).symm
    _ ≤ ∏ i ∈ s, Real.exp (t * w i) := by
      apply Finset.prod_le_prod
      · intro i hi
        have hiw := hw i hi
        positivity
      · intro i hi
        linarith [Real.add_one_le_exp (t * w i)]
    _ = Real.exp (t * ∑ i ∈ s, w i) := by rw [Finset.mul_sum, Real.exp_sum]

/-- The same estimate after dividing by the positive parameter. -/
theorem subset_mass_le_exp_div_pow {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (k : ℕ) (t : ℝ) (ht : 0 < t) (hw : ∀ i ∈ s, 0 ≤ w i) :
    subsetWeightMass s w k ≤ Real.exp (t * ∑ i ∈ s, w i) / t ^ k := by
  apply (le_div_iff₀ (pow_pos ht k)).2
  simpa only [mul_comm] using subset_mass_mul_pow_le_exp s w k t ht.le hw

/-- If each selected prime is charged `C/p`, the total over all `k`-element
subsets of `[y,y²]` is at most `(4*C*e/k)^k`.  This is superexponentially
small in `k` for each fixed `C`, providing the decay needed after the
smooth-divisor pigeonhole step. -/
theorem weighted_prime_band_subsets_le (y C : ℝ) (hy : 1 < y) (hC : 0 < C)
    (k : ℕ) :
    subsetWeightMass (primeInterval y (y ^ 2)) (fun p ↦ C / (p : ℝ)) k ≤
      (4 * C * Real.exp 1 / (k : ℝ)) ^ k := by
  classical
  by_cases hk : k = 0
  · subst k
    simp [subsetWeightMass]
  · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    let s := primeInterval y (y ^ 2)
    let w : ℕ → ℝ := fun p ↦ C / (p : ℝ)
    let t : ℝ := (k : ℝ) / (4 * C)
    have ht : 0 < t := by dsimp [t]; positivity
    have hw : ∀ p ∈ s, 0 ≤ w p := by intro p hp; dsimp [w]; positivity
    have hband : (∑ p ∈ s, (1 : ℝ) / (p : ℝ)) ≤ 4 :=
      prime_reciprocal_between_y_and_y_sq_le_four y hy
    have hsum : (∑ p ∈ s, w p) ≤ 4 * C := by
      calc
        (∑ p ∈ s, w p) = C * ∑ p ∈ s, (1 : ℝ) / (p : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p hp
          dsimp [w]
          ring
        _ ≤ C * 4 := mul_le_mul_of_nonneg_left hband hC.le
        _ = 4 * C := by ring
    have htk : t * (∑ p ∈ s, w p) ≤ (k : ℝ) := by
      calc
        _ ≤ t * (4 * C) := mul_le_mul_of_nonneg_left hsum ht.le
        _ = (k : ℝ) := by dsimp [t]; field_simp
    have hE : Real.exp (t * ∑ p ∈ s, w p) ≤ Real.exp (k : ℝ) :=
      Real.exp_le_exp.mpr htk
    have hquot : Real.exp (k : ℝ) / t ^ k =
        (4 * C * Real.exp 1 / (k : ℝ)) ^ k := by
      rw [← Real.exp_one_pow k, ← div_pow]
      dsimp [t]
      congr 1
      field_simp
    calc
      subsetWeightMass s w k ≤ Real.exp (t * ∑ p ∈ s, w p) / t ^ k :=
        subset_mass_le_exp_div_pow s w k t ht hw
      _ ≤ Real.exp (k : ℝ) / t ^ k := div_le_div_of_nonneg_right hE (pow_nonneg ht.le _)
      _ = (4 * C * Real.exp 1 / (k : ℝ)) ^ k := hquot

#print axioms subset_mass_mul_pow_le_exp
#print axioms subset_mass_le_exp_div_pow
#print axioms weighted_prime_band_subsets_le

end Erdos975PrimeBandSieve975
