import Submission.GPY.CombinedMomentLimits

/-!
# A two-shift sieve majorant

This file specializes the unconditional unweighted Selberg/GPY mass formula
from the local corpus.  It uses only a fixed, highly smoothed divisor weight;
no prime-distribution hypothesis is used in the two-shift estimate.
-/

open Filter Real Finset
open scoped Topology BigOperators ArithmeticFunction.Moebius
set_option maxHeartbeats 10000000

namespace PositiveGap.Sieve

open GPY.Detector GPY.DivisorExpansion GPY.MixedCombination GPY.CombinedMoments
open GPY.CombinedLocalScaling GPY.CombinedLocal GPY.HighSmoothTail GPY.Bridge
open GPY.CombinedMomentLimits

/-- Fixed smoothing degree. -/
def ell : ℕ := smoothThreshold 2

/-- The scaling makes the weight at a pair of large primes equal to `(log R)^2`. -/
noncomputable def coefficient (_ : ℕ) : ℝ := ((2 + ell).factorial : ℝ)

def degree (_ : ℕ) : ℕ := ell

def singletonIndex : Finset ℕ := {0}

noncomputable def mass (X H R : ℕ) : ℝ :=
  combinedMass X H R 2 singletonIndex degree coefficient

noncomputable def massLimit : ℝ :=
  combinedConstant 2 2 singletonIndex degree coefficient / (Nat.factorial 2 : ℝ)

noncomputable def massBound : ℝ := |massLimit| + 1

theorem massBound_pos : 0 < massBound := by
  unfold massBound
  linarith [abs_nonneg massLimit]

/-- If all tuple entries are primes larger than the sieve level, the only
sieve divisor of their product is one. -/
theorem small_divisor_eq_one {R n d : ℕ} {S : Finset ℕ}
    (hd : d ∈ Finset.Icc 1 R)
    (hbig : ∀ h ∈ S, R < n + h)
    (hprime : ∀ h ∈ S, (n + h).Prime)
    (hdiv : d ∣ tupleProduct S n) : d = 1 := by
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpD : p ∣ tupleProduct S n := hpd.trans hdiv
  unfold tupleProduct at hpD
  obtain ⟨h, hh, hph⟩ := Prime.exists_mem_finset_dvd hp.prime hpD
  have hpeq : p = n + h := (Nat.prime_dvd_prime_iff_eq hp (hprime h hh)).1 hph
  have hp_le_d : p ≤ d := Nat.le_of_dvd (by have := (Finset.mem_Icc.mp hd).1; omega) hpd
  have hd_le_R := (Finset.mem_Icc.mp hd).2
  have hp_gt_R := hbig h hh
  omega

/-- The chosen divisor weight has a constant known value at two primes above
its truncation level. -/
theorem combinedTruncated_eq_log_sq {R n : ℕ} {S : Finset ℕ}
    (hR : 2 ≤ R) (hcard : S.card = 2)
    (hbig : ∀ h ∈ S, R < n + h)
    (hprime : ∀ h ∈ S, (n + h).Prime) :
    combinedTruncated R S singletonIndex degree coefficient n = Real.log (R : ℝ) ^ 2 := by
  classical
  have hlog : Real.log (R : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < R by omega)))
  have hfactorial : (((2 + ell).factorial : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero (2 + ell))
  unfold combinedTruncated divisorWeight
  rw [Finset.sum_eq_single 1]
  · simp only [one_dvd, if_true]
    unfold combinedCoefficient singletonIndex degree coefficient gpyCoefficient
    simp only [Finset.sum_singleton, one_div, Nat.cast_one, div_one,
      ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul, hcard]
    rw [pow_add]
    field_simp
    <;> ring
  · intro d hd hd1
    by_cases hdiv : d ∣ tupleProduct S n
    · exact False.elim (hd1 (small_divisor_eq_one hd hbig hprime hdiv))
    · simp [hdiv]
  · intro h1
    exfalso
    exact h1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- One numerical bound, independent of the logarithmic window parameter,
for the two-shift unweighted sieve mass. -/
theorem eventually_mass_le (eta : ℝ) (heta : 0 < eta) :
    ∀ᶠ X : ℕ in atTop,
      mass X (window eta X) (level (1 / 8) X) ≤
        massBound * ((X : ℝ) * (window eta X : ℝ) ^ 2 *
          Real.log (level (1 / 8) X : ℝ) ^ 2) := by
  have hlim := tendsto_combinedMass eta (1 / 8) heta (by norm_num) (by norm_num)
    2 singletonIndex degree coefficient (by
      intro i hi
      exact le_rfl)
  have hlim' : Tendsto (fun X : ℕ =>
      mass X (window eta X) (level (1 / 8) X) /
        combinedBase X (window eta X) (level (1 / 8) X) 2) atTop (𝓝 massLimit) := by
    simpa only [mass, massLimit] using hlim
  have hlt : massLimit < massBound := by
    unfold massBound
    linarith [le_abs_self massLimit]
  have hevent := hlim'.eventually (Iio_mem_nhds hlt)
  filter_upwards [hevent, eventually_combined_sizes eta (1 / 8) heta (by norm_num)]
    with X hx hs
  have hbase : 0 < combinedBase X (window eta X) (level (1 / 8) X) 2 :=
    combinedBase_pos (by omega) hs.2.1 hs.2.2
  have h := (div_lt_iff₀ hbase).1 hx
  change mass X (window eta X) (level (1 / 8) X) ≤
    massBound * combinedBase X (window eta X) (level (1 / 8) X) 2
  linarith

#print axioms small_divisor_eq_one
#print axioms combinedTruncated_eq_log_sq
#print axioms eventually_mass_le

end PositiveGap.Sieve
