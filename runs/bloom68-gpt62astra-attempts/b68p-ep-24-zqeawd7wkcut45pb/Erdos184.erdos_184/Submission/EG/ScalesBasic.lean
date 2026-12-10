import Submission.EG.Defs

/-! # The slow scale

These are functions of the **ambient** order; in particular the sparse branch
will use `r₀ s`, not the larger radius at the stopping test. All asymptotic
statements are ordinary eventualities at `atTop` (hence can be intersected
before choosing a single natural base-order cutoff).
-/

namespace EG.Scales
open Filter Real

noncomputable section

def y (s : ℝ) : ℝ := log (log s)
def ε (s : ℝ) : ℝ := 1 / (y s)^2
def r₀ (s : ℝ) : ℝ := s ^ ε s
/-- Maximum order of a recursive child, before rounding down. -/
def cap (s : ℝ) : ℝ := s ^ (1 - ε s / 5)
/-- Permitted inflation of the priced order at one call. -/
def factor (B s : ℝ) : ℝ := 1 + B / (y s)^4

theorem tendsto_y : Tendsto y atTop atTop := tendsto_log_atTop.comp tendsto_log_atTop

theorem tendsto_ε : Tendsto ε atTop (nhds 0) := by
  change Tendsto (fun s => 1 / (y s)^2) _ _
  simpa [one_div, Pi.inv_def] using
    (((tendsto_pow_atTop (n := 2) (by decide)).comp tendsto_y).inv_tendsto_atTop)

theorem ε_pos {s : ℝ} (hy : 0 < y s) : 0 < ε s := by unfold ε; positivity

theorem ε_le_one {s : ℝ} (hy : 1 ≤ y s) : ε s ≤ 1 := by
  apply (div_le_iff₀ (by positivity : 0 < (y s)^2)).2
  simpa using (one_le_pow₀ hy (n := 2))

theorem r₀_pos {s : ℝ} (hs : 0 < s) : 0 < r₀ s := rpow_pos_of_pos hs _

theorem log_r₀ {s : ℝ} (hs : 1 < s) : log (r₀ s) = exp (y s) / (y s)^2 := by
  rw [r₀, log_rpow (by linarith), y, exp_log (log_pos hs)]
  unfold ε y
  ring

/-- The key domination estimate: `log r₀ / log log s = exp y / y^3 → ∞`. -/
theorem tendsto_log_r₀_div_y : Tendsto (fun s => log (r₀ s) / y s) atTop atTop := by
  refine ((tendsto_exp_div_pow_atTop 3).comp tendsto_y).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
  rw [Function.comp_apply, log_r₀ hs, div_div, pow_succ (y s) 2]

/-- Every fixed polylogarithm is eventually beaten by *any positive power*
of the initial radius. The exponent `K` need not be integral. -/
theorem eventually_polylog_le (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s : ℝ in atTop, (log s)^K ≤ (r₀ s)^δ := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_y.eventually_gt_atTop 0,
    tendsto_log_r₀_div_y.eventually_ge_atTop (K / δ)] with s hs hy h
  apply (log_le_log_iff (rpow_pos_of_pos (log_pos hs) _) (rpow_pos_of_pos (r₀_pos (by linarith)) _)).mp
  rw [log_rpow (log_pos hs), log_rpow (r₀_pos (by linarith))]
  change K * y s ≤ _
  exact (div_le_div_iff₀ hδ hy).mp h |>.trans_eq (mul_comm ..)

theorem tendsto_r₀_pow_div_polylog (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun s => (r₀ s)^δ / (log s)^K) atTop atTop := by
  apply tendsto_atTop_mono' _ _ tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_polylog_le (K+1) hδ] with s hs h
  apply (le_div_iff₀ (rpow_pos_of_pos (log_pos hs) _)).2
  simpa [rpow_add (log_pos hs), mul_comm] using h

theorem tendsto_r₀ : Tendsto r₀ atTop atTop := by
  simpa using tendsto_r₀_pow_div_polylog 0 (δ := 1) one_pos

/-- An arbitrary fixed coefficient and powers of **both** logarithms can be
absorbed. This is useful for little-o estimates with absolute constants. -/
theorem eventually_absorb (c K : ℝ) (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s : ℝ in atTop, c * (log s)^K * (y s)^d ≤ (r₀ s)^δ := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_y.eventually_ge_atTop 0,
    (tendsto_r₀_pow_div_polylog (K + d) hδ).eventually_ge_atTop (max c 0)] with s hs hy h
  have hlog := log_pos hs
  have h' := (le_div_iff₀ (rpow_pos_of_pos hlog (K+d))).mp h
  rw [rpow_add hlog, rpow_natCast] at h'
  calc c * (log s)^K * (y s)^d
      ≤ max c 0 * (log s)^K * (y s)^d := by gcongr; exact le_max_left ..
    _ ≤ max c 0 * (log s)^K * (log s)^d := by gcongr; exact log_le_self hlog.le
    _ ≤ _ := by simpa only [mul_assoc] using h'

/-- Raising the sparse denominator to `t` removes `ε*t` from the exponent. -/
theorem div_r₀_pow {s : ℝ} (hs : 0 < s) (t : ℝ) :
    s / (r₀ s)^t = s ^ (1 - ε s * t) := by
  rw [rpow_sub hs, rpow_one, rpow_mul hs.le]; rfl

theorem cap_eq (s : ℝ) : cap s = s ^ (1 - 1/(5*(y s)^2)) := by
  rw [cap, ε, div_div, mul_comm ((y s)^2)]

theorem cap_lt {s : ℝ} (hs : 1 < s) (hy : 0 < y s) : cap s < s :=
  rpow_lt_self_of_one_lt hs (by linarith [ε_pos hy])

theorem cap_lt_of_three_le {s : ℝ} (hs : 3 ≤ s) : cap s < s := by
  apply cap_lt (by linarith)
  exact log_pos ((lt_log_iff_exp_lt (by linarith : 0 < s)).mpr (exp_one_lt_three.trans_le hs))

/-- Loglog progress for nontrivial children. -/
theorem loglog_progress {s t : ℝ} (hs : 1 < s) (hy : 1 ≤ y s)
    (ht : 1 < t) (h : t ≤ cap s) : y t ≤ y s - ε s / 5 := by
  have ha : 0 < 1 - ε s / 5 := by linarith [ε_le_one hy]
  have hl := log_le_log (by linarith : 0 < t) h
  rw [cap, log_rpow (by linarith)] at hl
  have hll := log_le_log (log_pos ht) hl
  rw [log_mul ha.ne' (log_pos hs).ne'] at hll
  unfold y
  linarith only [hll, log_le_sub_one_of_pos ha]

/-- Also covers orders zero and one (Lean's totalized `loglog` is zero there). -/
theorem loglog_progress_nat {s : ℝ} {n : ℕ} (hs : 1 < s) (hy : 1 ≤ y s)
    (h : (n : ℝ) ≤ cap s) : y n ≤ y s - ε s / 5 := by
  rcases le_or_gt n 1 with hsmall | hn
  · interval_cases n <;> simp only [Nat.cast_zero, Nat.cast_one, y, log_one, log_zero] <;>
      change 0 ≤ y s - ε s / 5 <;> linarith [ε_le_one hy]
  · exact loglog_progress hs hy (by exact_mod_cast hn) h

end
end EG.Scales
