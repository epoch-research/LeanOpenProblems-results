import Submission.Maynard.WeightedPintz
import Submission.Maynard.SampledRemainders

/-!
# Bombieri–Vinogradov remainder for an outside prime

An additional tuple coordinate with divisor fixed to one tests an outside
shift without changing the original multidimensional weight.  The verified
fixed-power BV theorem therefore controls its prime-log moment, uniformly in
all outside shifts up to `X` and with arbitrary fixed logarithmic savings.
We also sum these remainders over any finite family of shifts.  The resulting
outside-prime local quadratic main term is *not* evaluated in this file.
-/

open Filter Finset Set Real
open scoped BigOperators Topology

namespace Maynard.OutsiderBV

open Maynard.MultiSieve Maynard.CoefficientSupport Maynard.CoefficientBounds
open Maynard.Presieve Maynard.PresieveBV Maynard.SampledRemainders
open Maynard.WeightedSupply Maynard.WeightedRemoval Maynard.WeightedPintz
open GPY.Bridge GPY.ScaleBounds

/-- Add an outside shift as the first coordinate. -/
def outsiderShifts {k : ℕ} (s : ℕ) (h : Fin k → ℕ) : Fin (k + 1) → ℕ :=
  Fin.cons s h

/-- The new coordinate has divisor one and imposes no divisor condition. -/
theorem outsider_divides_iff {k : ℕ} (s : ℕ) (h d : Fin k → ℕ) (n : ℕ) :
    DividesShifts (outsiderShifts s h) (extendVector 1 d) n ↔ DividesShifts h d n := by
  simp [DividesShifts, Fin.forall_fin_succ, outsiderShifts, extendVector]

theorem outsider_divisorSum {k : ℕ} (s : ℕ) (h : Fin k → ℕ)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ) (n : ℕ) :
    divisorSum (extendSupport 1 D) (extendCoeff coeff) (outsiderShifts s h) n =
      divisorSum D coeff h n := by
  classical
  unfold divisorSum extendSupport
  rw [Finset.sum_image (extendVector_injective 1).injOn]
  apply Finset.sum_congr rfl
  intro d hd
  change (if DividesShifts (outsiderShifts s h) (extendVector 1 d) n then
      extendCoeff coeff (extendVector 1 d) else 0) = _
  simp only [outsider_divides_iff]
  simp only [extendCoeff, extendVector, Fin.tail_cons]

theorem outsider_sieveWeight {k : ℕ} (s : ℕ) (h : Fin k → ℕ)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ) (n : ℕ) :
    sieveWeight (extendSupport 1 D) (extendCoeff coeff) (outsiderShifts s h) n =
      sieveWeight D coeff h n := by
  unfold sieveWeight
  rw [outsider_divisorSum]

/-- Actual prime-log moment at a shift not necessarily belonging to the tuple. -/
noncomputable def outsiderTheta {k : ℕ} (X W v : ℕ)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ)
    (h : Fin k → ℕ) (s : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc X (2 * X)).filter (fun n => n ≡ v [MOD W]),
    GPY.Detector.theta (n + s) * sieveWeight D coeff h n

/-- Its exact local prime main term, after the one-coordinate embedding. -/
noncomputable def outsiderMain {k : ℕ} (X W v : ℕ)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ)
    (h : Fin k → ℕ) (s : ℕ) : ℝ :=
  prePrimeMain X W v (extendSupport 1 D) (extendCoeff coeff) (outsiderShifts s h) 0

theorem outsiderTheta_eq_preTheta {k : ℕ} (X W v : ℕ)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ)
    (h : Fin k → ℕ) (s : ℕ) :
    outsiderTheta X W v D coeff h s =
      preThetaMoment X W v (extendSupport 1 D) (extendCoeff coeff) (outsiderShifts s h) 0 := by
  unfold outsiderTheta preThetaMoment
  apply Finset.sum_congr rfl
  intro n hn
  change GPY.Detector.theta (n + s) * sieveWeight D coeff h n =
    GPY.Detector.theta (n + s) *
      sieveWeight (extendSupport 1 D) (extendCoeff coeff) (outsiderShifts s h) n
  rw [outsider_sieveWeight]

/-- Unconditional fixed-power BV remainder, uniform for every outside shift
at most the ambient scale and every polylogarithmic pre-sieve. -/
theorem eventually_sampled_outsiderTheta_error_le
    (δ : ℝ) (hδ : 0 < δ) (hδq : δ < 1 / 4)
    (k t w : ℕ) (F : (Fin k → ℝ) → ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∀ (W v : ℕ) (h : Fin k → ℕ) (s : ℕ),
      0 < W → Squarefree W → (W : ℝ) ≤ logScale X ^ w → s ≤ X →
      let R := level δ X
      let D := validVectors k R W
      let coeff := sampledCoefficient R W F
      |outsiderTheta X W v D coeff h s - outsiderMain X W v D coeff h s| ≤
        4 * (X : ℝ) / logScale X ^ t := by
  have hbv := eventually_preTheta_error_le δ hδ hδq (k + 1) (5 * k) t w
  filter_upwards [eventually_ge_atTop 1, hbv] with X hX hBV
  intro W v h s hW hWsf hWsize hs
  let R := level δ X
  let D := validVectors k R W
  let coeff := sampledCoefficient R W F
  have hp : ∀ d ∈ D, ∀ j, 0 < d j := fun d hd => (mem_validVectors_iff.mp hd).1
  have hR : ∀ d ∈ D, (∏ j, d j) ≤ level δ X :=
    fun d hd => (mem_validVectors_iff.mp hd).2.1
  have hsq : ∀ d ∈ D, Squarefree (∏ j, d j) :=
    fun d hd => (mem_validVectors_iff.mp hd).2.2.1
  have hcop : ∀ d ∈ D, Nat.Coprime W (∏ j, d j) :=
    fun d hd => (mem_validVectors_iff.mp hd).2.2.2
  have hcoeff : ∀ d ∈ D, |coeff d| ≤ logScale X ^ (5 * k) :=
    fun d hd => sampledCoefficient_abs_le_ambient (level_le_scale hδ.le hX) F hF hd
  obtain ⟨hp', hR', hcoeff'⟩ := extended_support_properties (W := 1) (by norm_num)
    D coeff (logScale X ^ (5 * k)) hp hR hcoeff
  have hR'' : ∀ d ∈ extendSupport 1 D, (∏ j, d j) ≤ level δ X := by
    intro d hd
    simpa only [one_mul] using hR' d hd
  have hsq' : ∀ d ∈ extendSupport 1 D, Squarefree (∏ j, d j) :=
    extended_support_squarefree (W := 1) (by simp) D hsq (by simp)
  have hcop' : ∀ d ∈ extendSupport 1 D, Nat.Coprime W (∏ j, d j) := by
    intro d hd
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    simpa only [extendVector_product, one_mul] using hcop e he
  have hshift : outsiderShifts s h (0 : Fin (k + 1)) ≤ X := by simpa [outsiderShifts] using hs
  have he := hBV W v (extendSupport 1 D) (extendCoeff coeff) (outsiderShifts s h) 0
    hW hWsf hWsize hp' hR'' hsq' hcop' hcoeff' hshift
  simpa only [outsiderTheta_eq_preTheta, outsiderMain] using he

/-- The BV errors can be summed over an arbitrary finite set of outside
shifts; the estimate is uniform in the tuple and in the shifts. -/
theorem eventually_sum_sampled_outsiderTheta_error_le
    (δ : ℝ) (hδ : 0 < δ) (hδq : δ < 1 / 4)
    (k t w : ℕ) (F : (Fin k → ℝ) → ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∀ (W v : ℕ) (h : Fin k → ℕ) (B : Finset ℕ),
      0 < W → Squarefree W → (W : ℝ) ≤ logScale X ^ w →
      (∀ s ∈ B, s ≤ X) →
      let R := level δ X
      let D := validVectors k R W
      let coeff := sampledCoefficient R W F
      |(∑ s ∈ B, outsiderTheta X W v D coeff h s) -
        (∑ s ∈ B, outsiderMain X W v D coeff h s)| ≤
        (B.card : ℝ) * (4 * (X : ℝ) / logScale X ^ t) := by
  have hsingle := eventually_sampled_outsiderTheta_error_le δ hδ hδq k t w F hF
  filter_upwards [hsingle] with X he
  intro W v h B hW hWsf hWsize hsh
  dsimp only
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ s ∈ B, |outsiderTheta X W v (validVectors k (level δ X) W)
        (sampledCoefficient (level δ X) W F) h s -
      outsiderMain X W v (validVectors k (level δ X) W)
        (sampledCoefficient (level δ X) W F) h s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s ∈ B, 4 * (X : ℝ) / logScale X ^ t := by
      apply Finset.sum_le_sum
      intro s hs
      exact he W v h s hW hWsf hWsize (hsh s hs)
    _ = _ := by simp

#print axioms outsider_divides_iff
#print axioms outsider_sieveWeight
#print axioms outsiderTheta_eq_preTheta
#print axioms eventually_sampled_outsiderTheta_error_le
#print axioms eventually_sum_sampled_outsiderTheta_error_le

end Maynard.OutsiderBV
