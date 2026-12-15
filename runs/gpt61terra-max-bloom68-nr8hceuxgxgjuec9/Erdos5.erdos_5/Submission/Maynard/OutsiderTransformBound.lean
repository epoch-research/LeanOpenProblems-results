import Submission.Maynard.OutsiderInclusion
import Submission.Maynard.PrimeEffectiveWeight
import Submission.GPY.CollisionDivisors

/-!
# A distance-factor bound for the outside Selberg transform

Möbius inclusion–exclusion and the all-coordinate prime transform bound give
a finite pointwise estimate for the outside inner transform.  The loss is
an explicit product of scalar distance-divisor budgets.  For nonzero
shift distances and a wheel containing small primes, each scalar budget is
bounded by the previously formalized large-prime collision factor.  No
averaging or estimate of the full local quadratic form is asserted here.
-/

open Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Maynard.OutsiderTransformBound

open Maynard.CoefficientSupport Maynard.IdealDiagonal Maynard.DualDiagonal
open Maynard.PrimeGWeights Maynard.PrimeInnerBounds Maynard.PrimeInnerSum
open Maynard.PrimeEffectiveWeight Maynard.FullPrimeInner Maynard.OutsiderDiagonal
open Maynard.OutsiderEdges Maynard.OutsiderInclusion Maynard.CollisionBudget
open Maynard.CollisionBound GPY.DivisorHarmonic GPY.SingularCollision
open GPY.CollisionDivisors

/-- The `B(n)=n/φ(n)²` factor is multiplicative on coprime inputs. -/
theorem B_mul_of_coprime {m n : ℕ} (h : Nat.Coprime m n) : B (m * n) = B m * B n := by
  unfold B
  rw [Nat.totient_mul h, Nat.cast_mul, Nat.cast_mul, mul_pow]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
  ring

/-- `B` as a real-valued multiplicative arithmetic function. -/
noncomputable def BAF : ArithmeticFunction ℝ := ⟨B, by simp [B]⟩

theorem BAF_apply (n : ℕ) : BAF n = B n := rfl

theorem BAF_multiplicative : BAF.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  constructor
  · simp [BAF, B_one]
  · intro m n hm hn hc
    exact B_mul_of_coprime hc

/-- Vector `B` factors multiply across coordinatewise coprime vectors. -/
theorem vectorB_vectorLcm {k : ℕ} (u a : Fin k → ℕ)
    (hc : ∀ i, Nat.Coprime (u i) (a i)) :
    vectorB (vectorLcm u a) = vectorB u * vectorB a := by
  unfold vectorB vectorLcm
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [(hc i).lcm_eq_mul, B_mul_of_coprime (hc i)]

/-- Allowedness descends to coordinatewise divisors. -/
theorem distanceAllowed_of_vectorDvd {k : ℕ} {h d u : Fin k → ℕ} {s : ℕ}
    (hd : DistanceAllowed h s d) (hud : VectorDvd u d) : DistanceAllowed h s u := by
  intro i
  exact Nat.Coprime.of_dvd_right (hud i) (hd i)

/-- The outside transform is zero when the requested vector itself meets a
forbidden distance prime. -/
theorem outsideInner_eq_zero_of_not_allowed {k : ℕ}
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ)
    (h : Fin k → ℕ) (s : ℕ) (u : Fin k → ℕ) (hu : ¬ DistanceAllowed h s u) :
    outsideInner D coeff h s u = 0 := by
  rw [outsideInner_eq_sum]
  apply Finset.sum_eq_zero
  intro d hd
  have hn : ¬ (VectorDvd u d ∧ DistanceAllowed h s d) :=
    fun hh => hu (distanceAllowed_of_vectorDvd hh.2 hh.1)
  simp [hn]

/-- The scalar squarefree distance-divisor budget, including the wheel
restriction and finite cutoff. -/
noncomputable def distanceScalar (W R t : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 R,
    if Squarefree a ∧ Nat.Coprime W a ∧ a ∣ t then B a else 0

theorem distanceScalar_nonneg (W R t : ℕ) : 0 ≤ distanceScalar W R t := by
  unfold distanceScalar
  apply Finset.sum_nonneg
  intro a ha
  split_ifs <;> simp [B_nonneg]

theorem one_le_distanceScalar {W R t : ℕ} (hR : 1 ≤ R) :
    1 ≤ distanceScalar W R t := by
  have h1 : 1 ∈ Finset.Icc 1 R := Finset.mem_Icc.mpr ⟨le_rfl, hR⟩
  unfold distanceScalar
  have h := Finset.single_le_sum (s := Finset.Icc 1 R)
    (f := fun a => if Squarefree a ∧ Nat.Coprime W a ∧ a ∣ t then B a else 0)
    (fun a ha => by split_ifs <;> simp [B_nonneg]) h1
  simpa [B_one] using h

/-- Product of the scalar distance budgets for all original coordinates. -/
noncomputable def distanceBudget {k : ℕ} (W R : ℕ) (h : Fin k → ℕ) (s : ℕ) : ℝ :=
  ∏ i, distanceScalar W R (Nat.dist s (h i))

theorem distanceBudget_nonneg {k : ℕ} (W R : ℕ) (h : Fin k → ℕ) (s : ℕ) :
    0 ≤ distanceBudget W R h s :=
  Finset.prod_nonneg (fun i hi => distanceScalar_nonneg _ _ _)

theorem one_le_distanceBudget {k W R : ℕ} (hR : 1 ≤ R) (h : Fin k → ℕ) (s : ℕ) :
    1 ≤ distanceBudget W R h s :=
  Finset.one_le_prod (fun i hi => one_le_distanceScalar hR)

/-- The valid-vector `B` sum over distance divisors is bounded by the
product of one-dimensional distance budgets. -/
theorem sum_valid_distance_B_le {k R W : ℕ} (h : Fin k → ℕ) (s : ℕ) :
    (∑ a ∈ (validVectors k R W).filter (DistanceDivides h s), vectorB a) ≤
      distanceBudget W R h s := by
  classical
  let f : ℕ → ℕ → ℝ := fun t a =>
    if Squarefree a ∧ Nat.Coprime W a ∧ a ∣ t then B a else 0
  let F : (Fin k → ℕ) → ℝ := fun a => ∏ i, f (Nat.dist s (h i)) (a i)
  let T := (validVectors k R W).filter (DistanceDivides h s)
  have hsub : T ⊆ boxTuples k R := by
    intro a ha
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
  have heq : (∑ a ∈ T, vectorB a) = ∑ a ∈ T, F a := by
    apply Finset.sum_congr rfl
    intro a ha
    have ha' := (Finset.mem_filter.mp ha).1
    have hdist := (Finset.mem_filter.mp ha).2
    have hv := mem_validVectors_iff.mp ha'
    unfold vectorB F
    apply Finset.prod_congr rfl
    intro i hi
    have hd := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
    have hs : Squarefree (a i) := Squarefree.squarefree_of_dvd hd hv.2.2.1
    have hc : Nat.Coprime W (a i) := Nat.Coprime.of_dvd_right hd hv.2.2.2
    simp [f, hs, hc, hdist i]
  have hF (a : Fin k → ℕ) : 0 ≤ F a := by
    unfold F
    apply Finset.prod_nonneg
    intro i hi
    dsimp [f]
    split_ifs <;> simp [B_nonneg]
  calc
    _ = ∑ a ∈ T, F a := heq
    _ ≤ ∑ a ∈ boxTuples k R, F a :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a ha hnot => hF a)
    _ = ∏ i : Fin k, ∑ a ∈ Finset.Icc 1 R, f (Nat.dist s (h i)) a := by
      unfold boxTuples F
      exact Finset.sum_prod_piFinset (Finset.Icc 1 R) _
    _ = _ := rfl

/-- Pointwise outside transform estimate with the exact distance budget. -/
theorem abs_outsideInner_coefficient_le {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hy : ∀ r ∈ Y, |y r| ≤ 1)
    (h : Fin k → ℕ) (s : ℕ) {u : Fin k → ℕ} (hu : u ∈ validVectors k R W) :
    |outsideInner (validVectors k R W) (coefficient Y y) h s u| ≤
      vectorB u * edgeSum W R ^ k * distanceBudget W R h s := by
  classical
  let D := validVectors k R W
  let C := edgeSum W R ^ k
  let T := D.filter (DistanceDivides h s)
  have hC : 0 ≤ C := pow_nonneg (edgeSum_nonneg W R) _
  by_cases hallow : DistanceAllowed h s u
  · rw [outsideInner_eq_valid_moebius_lcm]
    rw [← Finset.sum_filter]
    change |∑ a ∈ T, vectorMu a * fullPrimeInner D (coefficient Y y) (vectorLcm u a)| ≤ _
    have hterm (a : Fin k → ℕ) (ha : a ∈ T) :
        |vectorMu a * fullPrimeInner D (coefficient Y y) (vectorLcm u a)| ≤
          vectorB u * C * vectorB a := by
      have ha' := (Finset.mem_filter.mp ha).1
      have hadist := (Finset.mem_filter.mp ha).2
      have hc : ∀ i, Nat.Coprime (u i) (a i) := fun i =>
        (Nat.Coprime.of_dvd_left (hadist i) (hallow i)).symm
      by_cases hv : vectorLcm u a ∈ D
      · have hh := abs_fullPrimeInner_coefficient_le Y y hY hy hv
        rw [vectorB_vectorLcm u a hc] at hh
        rw [abs_mul]
        calc
          _ ≤ 1 * ((vectorB u * vectorB a) * C) := by
            exact mul_le_mul (abs_vectorMu_le_one a) hh (abs_nonneg _) (by norm_num)
          _ = _ := by ring
      · have hz := fullPrimeInner_eq_zero_of_not_valid (coefficient Y y) hv
        rw [hz, mul_zero, abs_zero]
        exact mul_nonneg (mul_nonneg (vectorB_nonneg u) hC) (vectorB_nonneg a)
    calc
      _ ≤ ∑ a ∈ T, |vectorMu a * fullPrimeInner D (coefficient Y y) (vectorLcm u a)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ T, vectorB u * C * vectorB a := Finset.sum_le_sum hterm
      _ = vectorB u * C * ∑ a ∈ T, vectorB a := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_valid_distance_B_le h s)
        (mul_nonneg (vectorB_nonneg u) hC)
  · rw [outsideInner_eq_zero_of_not_allowed _ _ h s u hallow, abs_zero]
    exact mul_nonneg (mul_nonneg (vectorB_nonneg u) hC) (distanceBudget_nonneg W R h s)

#print axioms B_mul_of_coprime
#print axioms BAF_multiplicative
#print axioms vectorB_vectorLcm
#print axioms sum_valid_distance_B_le
#print axioms abs_outsideInner_coefficient_le

end Maynard.OutsiderTransformBound
