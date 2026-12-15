import Submission.Maynard.PrimeInnerSum

/-!
# The all-coordinate reciprocal-totient Selberg transform

An outside prime has divisor one in an extra coordinate, so every original
coordinate carries the reciprocal-totient prime kernel.  This file proves an
exact finite inversion and a uniform bound for that transform, with no
selected coordinate and no outside-shift restriction.  The bound costs only
one convergent reciprocal-square sum per coordinate.
-/

open Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Maynard.FullPrimeInner

open Maynard.CoefficientSupport Maynard.CoefficientBounds Maynard.IdealDiagonal
open Maynard.PrimeKernel Maynard.PrimeInversion Maynard.PrimeGWeights
open Maynard.PrimeInnerBounds Maynard.PrimeInnerSum Maynard.WeightedMobius
open Maynard.CollisionBudget Maynard.CollisionBound
open GPY.DivisorHarmonic

/-- The reciprocal-totient inner transform with no distinguished coordinate. -/
noncomputable def fullPrimeInner {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (u : Fin k → ℕ) : ℝ :=
  ∑ d ∈ D, if VectorDvd u d then coeff d / vectorPhi d else 0

/-- The exact weighted-Möbius interval kernel in all coordinates. -/
noncomputable def fullIntervalKernel {k : ℕ} (u r : Fin k → ℕ) : ℝ :=
  ∏ j, if u j ∣ r j then
    ((μ (r j) : ℤ) : ℝ) * (u j : ℝ) / ((r j).totient : ℝ) else 0

/-- Factorization of the weighted divisor interval in every coordinate. -/
theorem vector_weighted_interval_all {k R : ℕ} (u r : Fin k → ℕ)
    (hr : ∀ j, 0 < r j) (hrR : ∀ j, r j ≤ R)
    (hsq : Squarefree (∏ j, r j)) :
    (∑ d ∈ boxTuples k R,
      if VectorDvd u d ∧ VectorDvd d r then vectorWeightedMu d else 0) =
        fullIntervalKernel u r := by
  classical
  have hcoord : ∀ j : Fin k, Squarefree (r j) := fun j =>
    Squarefree.squarefree_of_dvd (Finset.dvd_prod_of_mem r (Finset.mem_univ j)) hsq
  calc
    _ = ∑ d ∈ boxTuples k R, ∏ j : Fin k,
        if u j ∣ d j ∧ d j ∣ r j then weightedMu (d j) else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.prod_ite_zero]
      simp only [Finset.mem_univ, true_implies]
      have hiff : (∀ j : Fin k, u j ∣ d j ∧ d j ∣ r j) ↔
          VectorDvd u d ∧ VectorDvd d r := by simp [VectorDvd, forall_and]
      by_cases hv : VectorDvd u d ∧ VectorDvd d r
      · rw [if_pos hv, if_pos (hiff.mpr hv)]
        rfl
      · rw [if_neg hv, if_neg (fun hh => hv (hiff.mp hh))]
    _ = ∏ j : Fin k, ∑ d ∈ Finset.Icc 1 R,
        if u j ∣ d ∧ d ∣ r j then weightedMu d else 0 := by
      unfold boxTuples
      exact Finset.sum_prod_piFinset (Finset.Icc 1 R)
        (fun j d => if u j ∣ d ∧ d ∣ r j then weightedMu d else 0)
    _ = fullIntervalKernel u r := by
      unfold fullIntervalKernel
      apply Finset.prod_congr rfl
      intro j hj
      exact sum_weightedMu_divisor_interval (hr j) (hrR j) (hcoord j) (u j)

/-- The same interval over the down-closed valid support. -/
theorem valid_weighted_interval_all {k R W : ℕ} (u r : Fin k → ℕ)
    (hr : r ∈ validVectors k R W) :
    (∑ d ∈ validVectors k R W,
      if VectorDvd u d ∧ VectorDvd d r then vectorWeightedMu d else 0) =
        fullIntervalKernel u r := by
  classical
  have hbox : validVectors k R W ⊆ boxTuples k R := fun d hd => (Finset.mem_filter.mp hd).1
  have hrbox := Fintype.mem_piFinset.mp (hbox hr)
  have hpos : ∀ j, 0 < r j := fun j => (Finset.mem_Icc.mp (hrbox j)).1
  have hbound : ∀ j, r j ≤ R := fun j => (Finset.mem_Icc.mp (hrbox j)).2
  have hsq := (mem_validVectors_iff.mp hr).2.2.1
  calc
    _ = ∑ d ∈ boxTuples k R,
        if VectorDvd u d ∧ VectorDvd d r then vectorWeightedMu d else 0 := by
      apply Finset.sum_subset hbox
      intro d hd hnot
      by_cases hv : VectorDvd u d ∧ VectorDvd d r
      · exact (hnot (valid_of_vectorDvd hr hv.2)).elim
      · simp [hv]
    _ = _ := vector_weighted_interval_all u r hpos hbound hsq

/-- Exact inversion in the prescribed mass `y` variables. -/
theorem fullPrimeInner_coefficient_expansion {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (u : Fin k → ℕ) :
    fullPrimeInner (validVectors k R W) (coefficient Y y) u =
      ∑ r ∈ Y, (y r / vectorPhi r) * fullIntervalKernel u r := by
  classical
  let D := validVectors k R W
  unfold fullPrimeInner
  calc
    _ = ∑ d ∈ D, ∑ r ∈ Y,
        if VectorDvd u d ∧ VectorDvd d r then
          (y r / vectorPhi r) * vectorWeightedMu d else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [coefficient_div_vectorPhi Y y d]
      rw [Finset.mul_sum]
      by_cases hud : VectorDvd u d
      · simp only [hud, if_true]
        apply Finset.sum_congr rfl
        intro r hr
        by_cases hdr : VectorDvd d r <;> simp [hud, hdr, mul_comm]
      · simp only [hud, if_false]
        apply Eq.symm
        apply Finset.sum_eq_zero
        intro r hr
        simp [hud]
    _ = ∑ r ∈ Y, ∑ d ∈ D,
        if VectorDvd u d ∧ VectorDvd d r then
          (y r / vectorPhi r) * vectorWeightedMu d else 0 := by rw [Finset.sum_comm]
    _ = ∑ r ∈ Y, (y r / vectorPhi r) * fullIntervalKernel u r := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [← valid_weighted_interval_all u r (hY hr), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hv : VectorDvd u d ∧ VectorDvd d r <;> simp [hv]

/-- Complete quotient-vector weight for the all-coordinate transform. -/
noncomputable def fullQuotientWeight {k : ℕ} (W : ℕ) (q : Fin k → ℕ) : ℝ :=
  ∏ j, edgeWeight W (q j)

theorem fullQuotientWeight_nonneg {k : ℕ} (W : ℕ) (q : Fin k → ℕ) :
    0 ≤ fullQuotientWeight W q :=
  Finset.prod_nonneg (fun j hj => edgeWeight_nonneg W _)

/-- The sum over the complete quotient box factors exactly. -/
theorem sum_fullQuotientWeight {k : ℕ} (W R : ℕ) :
    (∑ q ∈ boxTuples k R, fullQuotientWeight W q) = edgeSum W R ^ k := by
  classical
  unfold fullQuotientWeight boxTuples
  rw [Finset.sum_prod_piFinset]
  simp [edgeSum]

/-- Quotients of allowed multiples are dominated by the complete box. -/
theorem sum_multiples_fullQuotientWeight_le {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (hY : Y ⊆ validVectors k R W)
    {u : Fin k → ℕ} (hu : u ∈ validVectors k R W) :
    (∑ r ∈ Y.filter (VectorDvd u), fullQuotientWeight W (quotientVector u r)) ≤
      edgeSum W R ^ k := by
  classical
  let T := Y.filter (VectorDvd u)
  let Q := T.image (quotientVector u)
  have hT : ∀ r ∈ T, VectorDvd u r := fun r hr => (Finset.mem_filter.mp hr).2
  have hinj := quotientVector_injOn u T hT
  have hQ : Q ⊆ boxTuples k R := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    exact quotientVector_mem_box hu (hY (Finset.mem_filter.mp hr).1) (hT r hr)
  calc
    _ = ∑ q ∈ Q, fullQuotientWeight W q := by rw [Finset.sum_image hinj]
    _ ≤ ∑ q ∈ boxTuples k R, fullQuotientWeight W q := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hQ
      intro q hq hnot
      exact fullQuotientWeight_nonneg W q
    _ = _ := sum_fullQuotientWeight W R

/-- The scalar factors from a valid multiple separate into a `B(u)`
factor and a squared-totient quotient weight. -/
theorem fullQuotientWeight_factor {k R W : ℕ} {u r : Fin k → ℕ}
    (hu : u ∈ validVectors k R W) (hr : r ∈ validVectors k R W)
    (hur : VectorDvd u r) :
    (1 / vectorPhi r) * (∏ j, (u j : ℝ) / ((r j).totient : ℝ)) =
      vectorB u * fullQuotientWeight W (quotientVector u r) := by
  classical
  have hscalar (j : Fin k) :
      (u j : ℝ) / ((r j).totient : ℝ) ^ 2 =
        B (u j) * edgeWeight W (quotientVector u r j) := by
    have hq := quotient_properties hu hr hur j
    have hphi : ((r j).totient : ℝ) =
        ((u j).totient : ℝ) * (((r j / u j).totient : ℕ) : ℝ) := by exact_mod_cast hq.2.2
    have he : edgeWeight W (quotientVector u r j) =
        1 / (((r j / u j).totient : ℝ) ^ 2) := by
      simp [edgeWeight, quotientVector, hq.1, hq.2.1]
    rw [he, hphi]
    simp only [B, mul_pow]
    ring
  unfold vectorPhi vectorB fullQuotientWeight
  calc
    _ = ∏ j, ((u j : ℝ) / ((r j).totient : ℝ) ^ 2) := by
      rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_pow]
      simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
      ring
    _ = ∏ j, (B (u j) * edgeWeight W (quotientVector u r j)) := by
      apply Finset.prod_congr rfl
      intro j hj
      exact hscalar j
    _ = _ := Finset.prod_mul_distrib

/-- An individual retained inversion summand obeys the separated quotient
weight bound. -/
theorem abs_full_summand_le {k R W : ℕ} {u r : Fin k → ℕ}
    (hu : u ∈ validVectors k R W) (hr : r ∈ validVectors k R W)
    (hur : VectorDvd u r) (y : ℝ) (hy : |y| ≤ 1) :
    |(y / vectorPhi r) * fullIntervalKernel u r| ≤
      vectorB u * fullQuotientWeight W (quotientVector u r) := by
  classical
  have hphi : 0 < vectorPhi r := by
    unfold vectorPhi
    exact Finset.prod_pos (fun j hj => by exact_mod_cast
      (Nat.totient_pos.mpr ((mem_validVectors_iff.mp hr).1 j)))
  have hk : |fullIntervalKernel u r| ≤ ∏ j, (u j : ℝ) / ((r j).totient : ℝ) := by
    unfold fullIntervalKernel
    rw [Finset.abs_prod]
    apply Finset.prod_le_prod
    · intro j hj
      exact abs_nonneg _
    · intro j hj
      simp only [if_pos (hur j)]
      have hμ := abs_moebius_real_le_one (r j)
      have hu0 : 0 ≤ (u j : ℝ) := Nat.cast_nonneg _
      have hφ0 : 0 ≤ ((r j).totient : ℝ) := Nat.cast_nonneg _
      rw [abs_div, abs_mul, abs_of_nonneg hu0, abs_of_nonneg hφ0]
      simpa only [one_mul] using
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hμ hu0) hφ0
  have hprod : 0 ≤ ∏ j, (u j : ℝ) / ((r j).totient : ℝ) := by
    apply Finset.prod_nonneg
    intro j hj
    positivity
  calc
    _ = (|y| / vectorPhi r) * |fullIntervalKernel u r| := by
      rw [abs_mul, abs_div, abs_of_pos hphi]
    _ ≤ (1 / vectorPhi r) * ∏ j, (u j : ℝ) / ((r j).totient : ℝ) := by
      apply mul_le_mul
      · exact div_le_div_of_nonneg_right hy hphi.le
      · exact hk
      · exact abs_nonneg _
      · positivity
    _ = _ := fullQuotientWeight_factor hu hr hur

/-- The all-coordinate prime inner transform is uniformly bounded by the
product of `B(uᵢ)` and a convergent reciprocal-square budget. -/
theorem abs_fullPrimeInner_coefficient_le {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hy : ∀ r ∈ Y, |y r| ≤ 1)
    {u : Fin k → ℕ} (hu : u ∈ validVectors k R W) :
    |fullPrimeInner (validVectors k R W) (coefficient Y y) u| ≤
      vectorB u * edgeSum W R ^ k := by
  classical
  rw [fullPrimeInner_coefficient_expansion Y y hY u]
  let T := Y.filter (VectorDvd u)
  have hfilter : (∑ r ∈ Y, |(y r / vectorPhi r) * fullIntervalKernel u r|) =
      ∑ r ∈ T, |(y r / vectorPhi r) * fullIntervalKernel u r| := by
    dsimp [T]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r hr
    by_cases hur : VectorDvd u r
    · simp [hur]
    · have hk : fullIntervalKernel u r = 0 := by
        unfold fullIntervalKernel
        have hnot : ∃ j, ¬ u j ∣ r j := by simpa [VectorDvd] using hur
        obtain ⟨j, hj⟩ := hnot
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
      simp [hur, hk]
  calc
    _ ≤ ∑ r ∈ Y, |(y r / vectorPhi r) * fullIntervalKernel u r| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r ∈ T, |(y r / vectorPhi r) * fullIntervalKernel u r| := hfilter
    _ ≤ ∑ r ∈ T, vectorB u * fullQuotientWeight W (quotientVector u r) := by
      apply Finset.sum_le_sum
      intro r hr
      exact abs_full_summand_le hu (hY (Finset.mem_filter.mp hr).1)
        (Finset.mem_filter.mp hr).2 (y r) (hy r (Finset.mem_filter.mp hr).1)
    _ = vectorB u * ∑ r ∈ T, fullQuotientWeight W (quotientVector u r) := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_multiples_fullQuotientWeight_le Y hY hu) (vectorB_nonneg u)

#print axioms vector_weighted_interval_all
#print axioms valid_weighted_interval_all
#print axioms fullPrimeInner_coefficient_expansion
#print axioms fullQuotientWeight_factor
#print axioms abs_fullPrimeInner_coefficient_le

end Maynard.FullPrimeInner
