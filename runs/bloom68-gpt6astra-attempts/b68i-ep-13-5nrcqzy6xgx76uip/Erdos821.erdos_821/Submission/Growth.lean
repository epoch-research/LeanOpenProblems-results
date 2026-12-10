import Submission.QuantitativeAntichain
import Submission.TargetSize
import Submission.Unbounded

/-!
# An unconditional subpower lower bound for totient multiplicities

Quantitatively bounded prime antichains give arbitrarily large targets `n` with
`gLocal n > exp ((log 2 / 16) * log n / log (log n))`.
This is stronger than unbounded multiplicity, but it does not give any fixed
positive power of `n`. The separate `TargetSize` module proves that the explicit
binary-family certificate is eventually below every such positive power.
Neither result settles the original near-linear conjecture.
-/

set_option autoImplicit false

namespace Erdos821Growth

open Erdos821Finite Erdos821CommonTarget Erdos821Unbounded

/-- An explicit pair of target and multiplicity bounds, with a free parameter
of every sufficiently large natural size. -/
theorem exists_parameter_bounds :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∃ n : ℕ,
      2 ^ k ≤ n ∧ n ≤ (2 * k) ^ (4 * k) ∧ 2 ^ k ≤ gLocal n := by
  obtain ⟨K, hK⟩ := Erdos821QuantitativeAntichain.exists_card_quadratic_bound
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨P, hcard, hP, hanti⟩ := hK k hk
  refine ⟨commonTarget P, ?_, ?_, ?_⟩
  · simpa only [hcard] using
      two_pow_card_le_commonTarget P (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩)
  · calc
      commonTarget P ≤ ((2 * k) ^ 2) ^ (2 * P.card) :=
        commonTarget_le_pow P ((2 * k) ^ 2) (fun p hp => (hP p hp).1)
          (fun p hp => (hP p hp).2.2)
      _ = (2 * k) ^ (4 * k) := by
        rw [hcard, ← pow_mul]
        congr 1
        omega
  · simpa only [hcard] using
      two_pow_card_le_gLocal_commonTarget P (fun p hp => (hP p hp).1) hanti

/-- Convert the explicit natural-power bounds into a subpower real estimate. -/
theorem logarithmic_certificate {k n : ℕ} (hk : 8 ≤ k)
    (hlo : 2 ^ k ≤ n) (hhi : n ≤ (2 * k) ^ (4 * k)) :
    Real.exp ((Real.log 2 / 16) * Real.log (n : ℝ) /
      Real.log (Real.log (n : ℝ))) < (2 : ℝ) ^ k := by
  have hkR : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := by linarith
  have hn0 : 0 < n := lt_of_lt_of_le (pow_pos (by decide) k) hlo
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn0
  have htwo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have htwo0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlow : (k : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    calc
      (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) := (Real.log_pow _ _).symm
      _ ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hlo)
  have hhalf : (k : ℝ) / 2 ≤ Real.log (n : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left htwo hk0.le]
  have hln : 1 < Real.log (n : ℝ) := by linarith
  have hln0 : 0 ≤ Real.log (n : ℝ) := by linarith
  have hll : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hln
  have hsquare : ((k : ℝ) / 2) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := by
    simpa only [pow_two] using
      mul_le_mul hhalf hhalf (by positivity : 0 ≤ (k : ℝ) / 2) hln0
  have hfactor : 2 * (k : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
    have hprod : 0 ≤ (k : ℝ) * ((k : ℝ) - 8) :=
      mul_nonneg hk0.le (sub_nonneg.mpr hkR)
    nlinarith
  have hlogfactor : Real.log (2 * (k : ℝ)) ≤
      2 * Real.log (Real.log (n : ℝ)) := by
    calc
      Real.log (2 * (k : ℝ)) ≤ Real.log ((Real.log (n : ℝ)) ^ 2) :=
        Real.log_le_log (by positivity) hfactor
      _ = _ := by rw [Real.log_pow]; norm_num
  have hupper : Real.log (n : ℝ) ≤
      4 * (k : ℝ) * Real.log (2 * (k : ℝ)) := by
    calc
      Real.log (n : ℝ) ≤ Real.log ((2 * (k : ℝ)) ^ (4 * k)) :=
        Real.log_le_log hnR (by exact_mod_cast hhi)
      _ = _ := by rw [Real.log_pow]; push_cast; ring
  have hratio : Real.log (n : ℝ) ≤
      8 * (k : ℝ) * Real.log (Real.log (n : ℝ)) := by
    calc
      Real.log (n : ℝ) ≤ 4 * (k : ℝ) * Real.log (2 * (k : ℝ)) := hupper
      _ ≤ 4 * (k : ℝ) * (2 * Real.log (Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hlogfactor (by positivity)
      _ = _ := by ring
  have hexponent : (Real.log 2 / 16) * Real.log (n : ℝ) /
      Real.log (Real.log (n : ℝ)) < (k : ℝ) * Real.log 2 := by
    apply (div_lt_iff₀ hll).mpr
    calc
      (Real.log 2 / 16) * Real.log (n : ℝ) ≤
          (Real.log 2 / 16) *
            (8 * (k : ℝ) * Real.log (Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = ((k : ℝ) * Real.log 2 * Real.log (Real.log (n : ℝ))) / 2 := by ring
      _ < (k : ℝ) * Real.log 2 * Real.log (Real.log (n : ℝ)) := by
        nlinarith [mul_pos (mul_pos hk0 htwo0) hll]
  calc
    Real.exp ((Real.log 2 / 16) * Real.log (n : ℝ) /
        Real.log (Real.log (n : ℝ))) < Real.exp ((k : ℝ) * Real.log 2) :=
      Real.exp_lt_exp.mpr hexponent
    _ = (2 : ℝ) ^ k := by rw [← Real.log_pow, Real.exp_log (by positivity)]

/-- Infinitely many targets have multiplicity larger than
`exp ((log 2 / 16) * log n / log (log n))`. This is an unconditional subpower
bound, not a fixed positive power bound. -/
theorem infinite_exp_log_div_log_log :
    {n : ℕ | Real.exp ((Real.log 2 / 16) * Real.log (n : ℝ) /
      Real.log (Real.log (n : ℝ))) < (gLocal n : ℝ)}.Infinite := by
  obtain ⟨K, hK⟩ := exists_parameter_bounds
  apply Set.infinite_of_forall_exists_gt
  intro B
  let k := max K (max 8 B)
  have hkK : K ≤ k := le_max_left _ _
  have hk8 : 8 ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hkB : B ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨n, hnlo, hnhi, hng⟩ := hK k hkK
  refine ⟨n, ?_, ?_⟩
  · exact lt_of_lt_of_le (logarithmic_certificate hk8 hnlo hnhi)
      (by exact_mod_cast hng)
  · exact lt_of_le_of_lt hkB (Nat.lt_two_pow_self.trans_le hnlo)

/-- The new lower-bound function itself is eventually smaller than every fixed
positive real power. This comparison makes no upper-bound claim about `gLocal`. -/
theorem eventually_exp_log_div_log_log_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp ((Real.log 2 / 16) * Real.log (n : ℝ) /
        Real.log (Real.log (n : ℝ))) ≤ (n : ℝ) ^ ε := by
  have ht : Filter.Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [ht.eventually_ge_atTop (max 1 ((Real.log 2 / 16) / ε)),
    Filter.eventually_ge_atTop (2 : ℕ)] with n hn hn2
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hM : 0 < Real.log (Real.log (n : ℝ)) := by
    have := (le_max_left 1 ((Real.log 2 / 16) / ε)).trans hn
    linarith
  have hc : Real.log 2 / 16 ≤ ε * Real.log (Real.log (n : ℝ)) := by
    have h := (div_le_iff₀ hε).mp
      ((le_max_right 1 ((Real.log 2 / 16) / ε)).trans hn)
    simpa only [mul_comm] using h
  rw [Real.rpow_def_of_pos hnR]
  apply Real.exp_le_exp.mpr
  apply (div_le_iff₀ hM).mpr
  calc
    (Real.log 2 / 16) * Real.log (n : ℝ) ≤
        (ε * Real.log (Real.log (n : ℝ))) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right hc hL
    _ = Real.log (n : ℝ) * ε * Real.log (Real.log (n : ℝ)) := by ring

end Erdos821Growth
