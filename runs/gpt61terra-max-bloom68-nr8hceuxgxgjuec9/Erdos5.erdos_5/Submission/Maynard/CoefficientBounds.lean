import Submission.Maynard.CoefficientSupport
import Submission.GPY.ConductorDecomposition

/-!
# Polylogarithmic size of Maynard coefficients

For arbitrary `y`-variables bounded by one and supported on the usual
product cutoff, the inverse-form coefficients are bounded by
`(1 + log R)^(5k)`.  The exponent is deliberately coarse: it is sufficient
for the previously verified fixed-power Bombieri–Vinogradov remainder.
The proof uses only elementary reciprocal-totient and divisor estimates,
and does not evaluate either local quadratic form.
-/

open Finset Filter Real
open scoped BigOperators ArithmeticFunction.Moebius Topology

namespace Maynard.CoefficientBounds

open Maynard.CoefficientSupport Maynard.MultiMass GPY.DivisorHarmonic
open GPY.TotientHarmonic GPY.ConductorDecomposition GPY.ScaleBounds GPY.Bridge

/-- A positive divisor has a polylogarithmic totient ratio uniformly below
an integer cutoff. -/
theorem totient_ratio_le_level {d R : ℕ} (hd : 0 < d) (hR : d ≤ R) :
    (d : ℝ) / (d.totient : ℝ) ≤ logScale R ^ 2 := by
  have hlog : Real.log (d : ℝ) ≤ Real.log (R : ℝ) :=
    Real.log_le_log (by exact_mod_cast hd) (by exact_mod_cast hR)
  have hdL : 0 ≤ 1 + Real.log (d : ℝ) := by
    have h := Real.log_natCast_nonneg d
    linarith
  have hpow : (1 + Real.log (d : ℝ)) ^ 2 ≤ logScale R ^ 2 := by
    apply pow_le_pow_left₀ hdL
    dsimp [logScale]
    linarith
  exact (totient_ratio_le_log_sq d hd).trans hpow

/-- The elementary estimate for one coordinate of a divisor vector. -/
theorem coordinate_div_totient_le {d r R : ℕ}
    (hd : 0 < d) (hr : 0 < r) (hdr : d ∣ r) (hR : d ≤ R) :
    (d : ℝ) / (r.totient : ℝ) ≤ logScale R ^ 2 * invTotient (r / d) := by
  have hq : 0 < r / d := Nat.div_pos (Nat.le_of_dvd hr hdr) hd
  have hφd : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hφq : (0 : ℝ) < (r / d).totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφprod : (0 : ℝ) < (d.totient : ℝ) * ((r / d).totient : ℝ) := mul_pos hφd hφq
  have hφle : (d.totient : ℝ) * ((r / d).totient : ℝ) ≤ (r.totient : ℝ) := by
    have hn := Nat.totient_super_multiplicative d (r / d)
    rw [Nat.mul_div_cancel' hdr] at hn
    exact_mod_cast hn
  change (d : ℝ) / (r.totient : ℝ) ≤
    logScale R ^ 2 * (1 / ((r / d).totient : ℝ))
  calc
    _ ≤ (d : ℝ) / ((d.totient : ℝ) * ((r / d).totient : ℝ)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg d) hφprod hφle
    _ = ((d : ℝ) / (d.totient : ℝ)) * (1 / ((r / d).totient : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (totient_ratio_le_level hd hR) (by positivity)

/-- The sum of reciprocal-totient products over the full coordinate box is
bounded by a fixed power of the logarithm. -/
theorem box_sum_invTotient_le (k R : ℕ) :
    (∑ q ∈ boxTuples k R, ∏ i, invTotient (q i)) ≤ logScale R ^ (3 * k) := by
  classical
  have hnonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 R, invTotient n :=
    Finset.sum_nonneg (fun n hn => invTotient_nonneg n)
  calc
    _ = (∑ n ∈ Finset.Icc 1 R, invTotient n) ^ k := by
      unfold boxTuples
      rw [Finset.sum_prod_piFinset]
      simp
    _ ≤ (logScale R ^ 3) ^ k :=
      pow_le_pow_left₀ hnonneg (sum_invTotient_le_log_cube R) k
    _ = _ := by rw [← pow_mul]

/-- The quotient vector for coordinatewise divisibility. -/
def quotientVector {k : ℕ} (d r : Fin k → ℕ) : Fin k → ℕ := fun i => r i / d i

/-- Division by a fixed positive divisor vector is injective on its
coordinatewise multiples. -/
theorem quotientVector_injOn {k : ℕ} (d : Fin k → ℕ)
    (T : Finset (Fin k → ℕ)) (hT : ∀ r ∈ T, VectorDvd d r) :
    Set.InjOn (quotientVector d) T := by
  intro r hr s hs heq
  funext i
  have h := congrFun heq i
  change r i / d i = s i / d i at h
  calc
    r i = d i * (r i / d i) := (Nat.mul_div_cancel' (hT r hr i)).symm
    _ = d i * (s i / d i) := by rw [h]
    _ = s i := Nat.mul_div_cancel' (hT s hs i)

/-- Quotient vectors of retained multiples lie in the full cutoff box. -/
theorem quotientVector_mem_box {k R W : ℕ} {d r : Fin k → ℕ}
    (hd : d ∈ validVectors k R W) (hr : r ∈ validVectors k R W)
    (hdr : VectorDvd d r) : quotientVector d r ∈ boxTuples k R := by
  have hd' := mem_validVectors_iff.mp hd
  have hr' := mem_validVectors_iff.mp hr
  apply Fintype.mem_piFinset.mpr
  intro i
  have hq : 0 < r i / d i := Nat.div_pos (Nat.le_of_dvd (hr'.1 i) (hdr i)) (hd'.1 i)
  have hp : 0 < ∏ j, r j := Finset.prod_pos (fun j hj => hr'.1 j)
  have hri : r i ≤ R :=
    (Nat.le_of_dvd hp (Finset.dvd_prod_of_mem r (Finset.mem_univ i))).trans hr'.2.1
  exact Finset.mem_Icc.mpr ⟨hq, (Nat.div_le_self _ _).trans hri⟩

/-- Reciprocal-totient products summed over coordinatewise multiples cost
at most `logScale R ^ (3k)`. -/
theorem sum_multiples_invTotient_le {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (hY : Y ⊆ validVectors k R W)
    {d : Fin k → ℕ} (hd : d ∈ validVectors k R W) :
    (∑ r ∈ Y.filter (VectorDvd d), ∏ i, invTotient (r i / d i)) ≤
      logScale R ^ (3 * k) := by
  classical
  let T := Y.filter (VectorDvd d)
  let Q := T.image (quotientVector d)
  have hT : ∀ r ∈ T, VectorDvd d r := fun r hr => (Finset.mem_filter.mp hr).2
  have hinj := quotientVector_injOn d T hT
  have hQ : Q ⊆ boxTuples k R := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    exact quotientVector_mem_box hd (hY (Finset.mem_filter.mp hr).1) (hT r hr)
  calc
    _ = ∑ q ∈ Q, ∏ i, invTotient (q i) := by
      rw [Finset.sum_image hinj]
      rfl
    _ ≤ ∑ q ∈ boxTuples k R, ∏ i, invTotient (q i) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hQ
      intro q hq hn
      exact Finset.prod_nonneg (fun i hi => invTotient_nonneg _)
    _ ≤ _ := box_sum_invTotient_le k R

/-- The Möbius/natural-number prefactor is at most the product of the
coordinates in absolute value. -/
theorem abs_moebius_prefactor_le {k : ℕ} (d : Fin k → ℕ) :
    |∏ i, ((μ (d i) : ℤ) : ℝ) * (d i : ℝ)| ≤ ∏ i, (d i : ℝ) := by
  rw [Finset.abs_prod]
  apply Finset.prod_le_prod
  · intro i hi
    exact abs_nonneg _
  · intro i hi
    have hd : (0 : ℝ) ≤ (d i : ℝ) := Nat.cast_nonneg _
    simp only [abs_mul, abs_of_nonneg hd]
    have hμ : |((μ (d i) : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d i))
    nlinarith

/-- At a retained multiple, the product of coordinate ratios has a uniform
polylogarithmic factor and a summable quotient-vector weight. -/
theorem prod_div_totient_le {k R W : ℕ} {d r : Fin k → ℕ}
    (hd : d ∈ validVectors k R W) (hr : r ∈ validVectors k R W)
    (hdr : VectorDvd d r) :
    (∏ i, (d i : ℝ) / ((r i).totient : ℝ)) ≤
      logScale R ^ (2 * k) * ∏ i, invTotient (r i / d i) := by
  have hd' := mem_validVectors_iff.mp hd
  have hr' := mem_validVectors_iff.mp hr
  have hp : 0 < ∏ i, d i := Finset.prod_pos (fun i hi => hd'.1 i)
  have hcoord (i : Fin k) : d i ≤ R :=
    (Nat.le_of_dvd hp (Finset.dvd_prod_of_mem d (Finset.mem_univ i))).trans hd'.2.1
  calc
    _ ≤ ∏ i, (logScale R ^ 2 * invTotient (r i / d i)) := by
      apply Finset.prod_le_prod
      · intro i hi
        positivity
      · intro i hi
        exact coordinate_div_totient_le (hd'.1 i) (hr'.1 i) (hdr i) (hcoord i)
    _ = (logScale R ^ 2) ^ k * ∏ i, invTotient (r i / d i) := by
      rw [Finset.prod_mul_distrib]
      simp
    _ = _ := by rw [← pow_mul]

/-- Every allowed inverse-form coefficient is bounded by a fixed logarithmic
power, uniformly in the pre-sieve modulus and the bounded `y` variables. -/
theorem coefficient_abs_le_log {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hy : ∀ r ∈ Y, |y r| ≤ 1)
    {d : Fin k → ℕ} (hd : d ∈ validVectors k R W) :
    |coefficient Y y d| ≤ logScale R ^ (5 * k) := by
  classical
  let T := Y.filter (VectorDvd d)
  let P : ℝ := ∏ i, (d i : ℝ)
  let C : ℝ := ∏ i, ((μ (d i) : ℤ) : ℝ) * (d i : ℝ)
  have hP : 0 ≤ P := Finset.prod_nonneg (fun i hi => Nat.cast_nonneg _)
  have hC : |C| ≤ P := abs_moebius_prefactor_le d
  have hinner : |∑ r ∈ T, y r / ∏ i, ((r i).totient : ℝ)| ≤
      ∑ r ∈ T, 1 / ∏ i, ((r i).totient : ℝ) := by
    calc
      _ ≤ ∑ r ∈ T, |y r / ∏ i, ((r i).totient : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro r hr
        have hrY := (Finset.mem_filter.mp hr).1
        have hden : 0 ≤ ∏ i : Fin k, ((r i).totient : ℝ) :=
          Finset.prod_nonneg (fun i hi => Nat.cast_nonneg _)
        simp only [abs_div, abs_of_nonneg hden]
        exact div_le_div_of_nonneg_right (hy r hrY) hden
  have hprod : ∀ r ∈ T, P * (1 / ∏ i, ((r i).totient : ℝ)) =
      ∏ i, (d i : ℝ) / ((r i).totient : ℝ) := by
    intro r hr
    rw [Finset.prod_div_distrib]
    dsimp [P]
    ring
  have hsum : (∑ r ∈ T, ∏ i, (d i : ℝ) / ((r i).totient : ℝ)) ≤
      logScale R ^ (2 * k) * logScale R ^ (3 * k) := by
    calc
      _ ≤ ∑ r ∈ T, logScale R ^ (2 * k) * ∏ i, invTotient (r i / d i) := by
        apply Finset.sum_le_sum
        intro r hr
        exact prod_div_totient_le hd (hY (Finset.mem_filter.mp hr).1) (Finset.mem_filter.mp hr).2
      _ = logScale R ^ (2 * k) * ∑ r ∈ T, ∏ i, invTotient (r i / d i) := by
        rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_multiples_invTotient_le Y hY hd)
        (pow_nonneg (by have := logScale_ge_one R; linarith) _)
  calc
    |coefficient Y y d| = |C| * |∑ r ∈ T, y r / ∏ i, ((r i).totient : ℝ)| := by
      simp only [coefficient, C, T, Finset.sum_filter, abs_mul]
    _ ≤ P * (∑ r ∈ T, 1 / ∏ i, ((r i).totient : ℝ)) :=
      mul_le_mul hC hinner (abs_nonneg _) hP
    _ = ∑ r ∈ T, ∏ i, (d i : ℝ) / ((r i).totient : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hprod
    _ ≤ logScale R ^ (2 * k) * logScale R ^ (3 * k) := hsum
    _ = logScale R ^ (5 * k) := by rw [← pow_add]; congr 1 <;> omega

/-- The actual sampled coefficients attached to any test bounded in `[0,1]`
satisfy the required fixed-dimensional logarithmic bound. -/
theorem sampledCoefficient_abs_le_log {k R W : ℕ}
    (F : (Fin k → ℝ) → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    {d : Fin k → ℕ} (hd : d ∈ validVectors k R W) :
    |sampledCoefficient R W F d| ≤ logScale R ^ (5 * k) := by
  apply coefficient_abs_le_log (validVectors k R W) (sampledY R F) (fun _ h => h) ?_ hd
  intro r hr
  exact sampledY_abs_le_one F hF r

#print axioms coordinate_div_totient_le
#print axioms box_sum_invTotient_le
#print axioms quotientVector_injOn
#print axioms quotientVector_mem_box
#print axioms sum_multiples_invTotient_le
#print axioms abs_moebius_prefactor_le
#print axioms prod_div_totient_le
#print axioms coefficient_abs_le_log
#print axioms sampledCoefficient_abs_le_log

end Maynard.CoefficientBounds
