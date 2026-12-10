import Mathlib

/-! # The logarithmic factorial score in Chebyshev's lower bound -/

namespace Erdos970.PrimeTerminal2

open Filter Real
open scoped Topology

noncomputable def facScore (n : ℕ) : ℝ :=
  Real.log ((30 * n).factorial : ℝ) - Real.log ((15 * n).factorial : ℝ) -
    Real.log ((10 * n).factorial : ℝ) - Real.log ((6 * n).factorial : ℝ) +
    Real.log (n.factorial : ℝ)

/-- After subtracting the common `k * (log n - 1)`, the normalized log factorial
at scale `k` has a finite limit. -/
private theorem tendsto_logFac_mul (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => log ((k * n).factorial : ℝ) / n - k * (log n - 1))
      atTop (𝓝 ((k : ℝ) * log k)) := by
  obtain ⟨a, ha, hs⟩ := Stirling.stirlingSeq_has_pos_limit_a
  have htop : Tendsto (fun n : ℕ => k * n) atTop atTop := tendsto_id.const_mul_atTop' hk
  have hd : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hS : Tendsto (fun n : ℕ => log (Stirling.stirlingSeq (k * n)) / n) atTop (𝓝 0) :=
    ((hs.comp htop).log ha.ne').div_atTop hd
  have hC : Tendsto (fun n : ℕ => (log 2 + log k) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  have hL : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hd
  have h := (hS.add ((hC.add hL).const_mul (1 / 2 : ℝ))).add_const ((k : ℝ) * log k)
  simp only [add_zero, mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Stirling.log_stirlingSeq_formula, Nat.cast_mul,
    Real.log_div (mul_ne_zero hk' hn') (Real.exp_ne_zero _), Real.log_exp,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (mul_ne_zero hk' hn'), Real.log_mul hk' hn']
  field_simp
  ring

/-- The `n log n` terms cancel because `30 - 15 - 10 - 6 + 1 = 0`. -/
theorem tendsto_facScore_div :
    Tendsto (fun n : ℕ => facScore n / n) atTop
      (𝓝 (14 * log 2 + 9 * log 3 + 5 * log 5)) := by
  have h := ((((tendsto_logFac_mul 30 (by decide)).sub (tendsto_logFac_mul 15 (by decide))).sub
    (tendsto_logFac_mul 10 (by decide))).sub (tendsto_logFac_mul 6 (by decide))).add
    (tendsto_logFac_mul 1 (by decide))
  have l30 := Real.log_mul (x := 2) (y := 15) (by norm_num) (by norm_num)
  have l15 := Real.log_mul (x := 3) (y := 5) (by norm_num) (by norm_num)
  have l10 := Real.log_mul (x := 2) (y := 5) (by norm_num) (by norm_num)
  have l6 := Real.log_mul (x := 2) (y := 3) (by norm_num) (by norm_num)
  norm_num1 at l30 l15 l10 l6
  simp only [Nat.cast_ofNat, Nat.cast_one, one_mul, log_one, add_zero] at h
  rw [l30, l15, l10, l6] at h
  convert h using 1
  · funext n
    unfold facScore
    ring
  · congr 1
    ring

/-- The limiting coefficient per `30n` is at least `(5/4) * log 2`, strictly
above `(31/25) * log 2`. -/
theorem eventually_facScore : ∀ᶠ n : ℕ in atTop,
    (31 / 25 : ℝ) * Real.log 2 * (30 * (n : ℝ)) ≤ facScore n := by
  have h3 := Real.log_le_log (x := (2 : ℝ)^3) (y := (3 : ℝ)^2) (by norm_num) (by norm_num)
  have h5 := Real.log_le_log (x := (2 : ℝ)^2) (y := 5) (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h3
  rw [Real.log_pow] at h5
  norm_num1 at h3 h5
  have hc : (31 / 25 : ℝ) * log 2 * 30 < 14 * log 2 + 9 * log 3 + 5 * log 5 := by
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  filter_upwards [tendsto_facScore_div.eventually_const_lt hc, eventually_gt_atTop (0 : ℕ)]
    with n h hn
  simpa only [mul_assoc] using (le_div_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mp h.le

end Erdos970.PrimeTerminal2

#print axioms Erdos970.PrimeTerminal2.facScore
#print axioms Erdos970.PrimeTerminal2.tendsto_facScore_div
#print axioms Erdos970.PrimeTerminal2.eventually_facScore
