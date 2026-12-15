import Submission.NearPower138

/-!
# Coarse prime-counting estimates

An eventual lower estimate at powers, derived from Chebyshev's inequality.
-/

open Filter
open scoped Topology

namespace TailPrimeCount

/-- A deliberately coarse consequence of Chebyshev: for each fixed q≥2,
    at least t^(q-1)/4 primes lie below t^q for all sufficiently large t. -/
theorem primeCounting_power (q : ℕ) (hq : 2 ≤ q) :
    ∀ᶠ t : ℕ in atTop, t ^ (q - 1) ≤ 4 * Nat.primeCounting (t ^ q) := by
  have hlittle := (Asymptotics.isLittleO_iff_nat_mul_le.mp Real.isLittleO_log_id_atTop) q
  have hlogt : ∀ᶠ t : ℕ in atTop, (q : ℝ) * Real.log t ≤ t := by
    have ht := tendsto_natCast_atTop_atTop.eventually hlittle
    filter_upwards [ht, eventually_ge_atTop (1 : ℕ)] with t ht ht1
    have hn : (0 : ℝ) ≤ t := by positivity
    have hln : 0 ≤ Real.log (t : ℝ) := Real.log_natCast_nonneg t
    simpa only [Real.norm_eq_abs, abs_of_nonneg hn, abs_of_nonneg hln, id_eq] using ht
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog2upper : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  filter_upwards [hlogt, eventually_ge_atTop (8 : ℕ)] with t htlog ht8
  have htp : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have ht8r : (8 : ℝ) ≤ t := by exact_mod_cast ht8
  have hqpos : 0 < q := by omega
  have hlogn : Real.log ((t ^ q : ℕ) : ℝ) ≤ t := by
    rw [Nat.cast_pow, Real.log_pow]
    exact htlog
  have htpow : (8 : ℝ) * t ≤ ((t ^ q : ℕ) : ℝ) := by
    have hpow : (t : ℝ) ^ 2 ≤ (t : ℝ) ^ q :=
      pow_le_pow_right₀ ht1 hq
    push_cast
    nlinarith
  have hlogplus : Real.log (((t ^ q : ℕ) : ℝ) + 1) ≤ ((t ^ q : ℕ) : ℝ) / 4 := by
    have hnpos : (0 : ℝ) < ((t ^ q : ℕ) : ℝ) := by positivity
    have hn1 : (1 : ℝ) ≤ ((t ^ q : ℕ) : ℝ) := by nlinarith
    have hle : ((t ^ q : ℕ) : ℝ) + 1 ≤ 2 * ((t ^ q : ℕ) : ℝ) := by nlinarith
    have hlogle := Real.log_le_log (by positivity : (0 : ℝ) < ((t ^ q : ℕ) : ℝ) + 1) hle
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hnpos)] at hlogle
    nlinarith
  have hnpos : (1 : ℝ) < ((t ^ q : ℕ) : ℝ) := by nlinarith
  have hlogn_pos : 0 < Real.log ((t ^ q : ℕ) : ℝ) := Real.log_pos hnpos
  have hcheb := (div_le_iff₀ hlogn_pos).mp (Chebyshev.pi_ge (t ^ q))
  have hcheb' : ((t ^ q : ℕ) : ℝ) * Real.log 2 -
      Real.log (((t ^ q : ℕ) : ℝ) + 1) ≤
        (Nat.primeCounting (t ^ q) : ℝ) * Real.log ((t ^ q : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hcheb
  have hmul : (Nat.primeCounting (t ^ q) : ℝ) * Real.log ((t ^ q : ℕ) : ℝ) ≤
      (Nat.primeCounting (t ^ q) : ℝ) * t :=
    mul_le_mul_of_nonneg_left hlogn (by positivity)
  have hnquarter : ((t ^ q : ℕ) : ℝ) ≤ 4 * (Nat.primeCounting (t ^ q) : ℝ) * t := by
    have hlogprod := mul_le_mul_of_nonneg_left hlog2 (show (0 : ℝ) ≤ ((t ^ q : ℕ) : ℝ) by positivity)
    nlinarith
  have hpowident : ((t ^ q : ℕ) : ℝ) = ((t ^ (q - 1) : ℕ) : ℝ) * t := by
    have he : q = (q - 1) + 1 := by omega
    conv_lhs => rw [he, pow_add]
    norm_num
  rw [hpowident] at hnquarter
  have hfin : ((t ^ (q - 1) : ℕ) : ℝ) ≤ 4 * (Nat.primeCounting (t ^ q) : ℝ) := by
    nlinarith
  exact_mod_cast hfin

#print axioms primeCounting_power
end TailPrimeCount
