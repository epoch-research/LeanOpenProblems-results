import Submission.Maynard.GeneralPolignac
import Submission.Maynard.SixthConsecutive
import Submission.Maynard.PolignacElementaryDensity

/-!
# Improved strong Polignac density in every positive modulus

The shifted sixth-moment `DHL*(395,2)` theorem improves the primorial density
coefficient for repeatedly occurring consecutive prime gaps.  The bound
holds for the set of distinct gap values divisible by each fixed positive
modulus, not for a density of prime-gap indices and not for every multiple.
-/

open Filter Finset Set Real
open scoped Topology

set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace Maynard.SixthPolignac

open Maynard.StrongPolignac Maynard.PolignacDensity Maynard.PolignacMultiples
open Maynard.PolignacElementaryDensity Maynard.GeneralPolignac
open Maynard.NaturalDifferenceDensity GPY.SingularSubsets

/-- The improved positive-dimensional fixed-tuple input. -/
theorem strongTupleProperty : StrongTupleProperty 395 := by
  intro S hcard hadm
  exact Maynard.SixthConsecutive.dhl_star_395_2 S hcard hadm

/-- The smaller primorial wheel and its symbolic density coefficient. -/
def densityWheel395 : ℕ := primorial 395

noncomputable def densityCoefficient395 : ℝ :=
  (densityWheel395.totient : ℝ) / (394 * (densityWheel395 : ℝ))

theorem densityCoefficient395_pos : 0 < densityCoefficient395 := by
  have hw : 0 < densityWheel395 := primorial_pos 395
  have hφ : (0 : ℝ) < densityWheel395.totient := by
    exact_mod_cast Nat.totient_pos.mpr hw
  have hwr : (0 : ℝ) < densityWheel395 := by exact_mod_cast hw
  exact div_pos hφ (mul_pos (by norm_num) hwr)

/-- Exact finite count for indices `m` whose gap value `q*m` recurs. -/
theorem qScaled_count_finite (q X : ℕ) (hq : 0 < q) :
    (X / densityWheel395) * densityWheel395.totient ≤
      394 * (countUpTo (qScaledSet q) X + 1) := by
  have h := Maynard.GeneralPolignac.qScaled_count_finite (k := 395)
    (by norm_num) strongTupleProperty q X hq
  simpa only [densityWheel395, Nat.reduceSub] using h

/-- A corresponding linear lower bound with a fixed additive error. -/
theorem qScaled_count_linear (q X : ℕ) (hq : 0 < q) :
    densityCoefficient395 * (X : ℝ) - (1 + (densityWheel395.totient : ℝ) / 394) ≤
      (countUpTo (qScaledSet q) X : ℝ) := by
  have hw : 0 < densityWheel395 := primorial_pos 395
  have hwr : (0 : ℝ) < densityWheel395 := by exact_mod_cast hw
  have hφ : (0 : ℝ) ≤ densityWheel395.totient := Nat.cast_nonneg _
  have hwX : X ≤ densityWheel395 * (X / densityWheel395 + 1) := by
    have hmod := Nat.mod_lt X hw
    have hdiv := Nat.mod_add_div X densityWheel395
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hwXr : (X : ℝ) ≤ (densityWheel395 : ℝ) *
      ((X / densityWheel395 : ℕ) + 1) := by exact_mod_cast hwX
  have hdiv : (X : ℝ) / (densityWheel395 : ℝ) ≤
      (X / densityWheel395 : ℕ) + 1 := by
    apply (div_le_iff₀ hwr).2
    rw [mul_comm]
    exact hwXr
  have hprod := mul_le_mul_of_nonneg_right hdiv hφ
  have hfinite : ((X / densityWheel395 : ℕ) : ℝ) * densityWheel395.totient ≤
      394 * ((countUpTo (qScaledSet q) X : ℝ) + 1) := by
    exact_mod_cast qScaled_count_finite q X hq
  dsimp [densityCoefficient395]
  have heq : (densityWheel395.totient : ℝ) / (394 * (densityWheel395 : ℝ)) *
      (X : ℝ) = ((X : ℝ) / (densityWheel395 : ℝ)) *
        (densityWheel395.totient : ℝ) / 394 := by
    field_simp
  rw [heq]
  linarith

/-- The count of recurring consecutive gaps divisible by `q` satisfies the
improved linear lower bound. -/
theorem divisibleCount_linear (q X : ℕ) (hq : 0 < q) :
    (densityCoefficient395 / (q : ℝ)) * (X : ℝ) -
      (1 + (densityWheel395.totient : ℝ) / 394 + densityCoefficient395) ≤
      (divisibleCount q X : ℝ) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hqX : X ≤ q * (X / q + 1) := by
    have hmod := Nat.mod_lt X hq
    have hdiv := Nat.mod_add_div X q
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hqXr : (X : ℝ) ≤ (q : ℝ) * ((X / q : ℕ) + 1) := by exact_mod_cast hqX
  have hfloor : (X : ℝ) / (q : ℝ) ≤ (X / q : ℕ) + 1 := by
    apply (div_le_iff₀ hqr).2
    rw [mul_comm]
    exact hqXr
  have hlin := qScaled_count_linear q (X / q) hq
  have hcount : (countUpTo (qScaledSet q) (X / q) : ℝ) ≤ divisibleCount q X := by
    exact_mod_cast qScaled_count_le_divisibleCount q X hq
  have hlin' : densityCoefficient395 * (X / q : ℕ) -
      (1 + (densityWheel395.totient : ℝ) / 394) ≤ (divisibleCount q X : ℝ) :=
    hlin.trans hcount
  exact linear_transfer_algebra densityCoefficient395
    (1 + (densityWheel395.totient : ℝ) / 394) (X : ℝ) ((X / q : ℕ) : ℝ)
      (q : ℝ) (divisibleCount q X : ℝ) densityCoefficient395_pos.le hfloor hlin'

/-- The lower density of strong Polignac gaps divisible by any fixed positive
`q` is at least `φ(395#)/(394*395#*q)`. -/
theorem divisible_positive_lower_density (q : ℕ) (hq : 0 < q) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      densityCoefficient395 / (q : ℝ) - ε ≤ (divisibleCount q X : ℝ) / (X : ℝ) := by
  let B : ℝ := 1 + (densityWheel395.totient : ℝ) / 394 + densityCoefficient395
  have hlim : Tendsto (fun X : ℕ => B / (X : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat B
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlim.eventually_lt_const hε] with X hX hsmall
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hlin := divisibleCount_linear q X hq
  change (densityCoefficient395 / (q : ℝ)) * (X : ℝ) - B ≤
    (divisibleCount q X : ℝ) at hlin
  have hdiv := linear_ratio_algebra (densityCoefficient395 / (q : ℝ)) B (X : ℝ)
    (divisibleCount q X : ℝ) hXpos hlin
  exact (sub_le_sub_left hsmall.le _).trans hdiv

#print axioms strongTupleProperty
#print axioms qScaled_count_finite
#print axioms divisibleCount_linear
#print axioms divisible_positive_lower_density

end Maynard.SixthPolignac
