import Submission.Proof.ClassSmooth126Bounds

/-! # Strict log-power margins for charging all classes of an owner -/
namespace Erdos970.Research.ClassSmooth126
open Real Filter
open scoped Topology
noncomputable section

/-- The saved factor `V=L^α` on a shortened conductor is applied *before*
the `W²` coefficient budget. The other price uses a signed cutoff at `W⁴`.
These limits are on the errors **after** multiplication by `W²` (i.e. as
fractions of `T` when the coefficient one-norm is `O(T W²)`). -/
theorem extraction_margins (A α : ℝ) (k : ℕ) (kept : 2*A+(3-2*A)*k < 0)
    (drop : 2*A+(3+2*A-α)*k < 0) :
    Tendsto (fun L : ℝ => (L^A)^2 * (2 * (16*L^3/(L^A)^2)^k)) atTop (𝓝 0) ∧
    Tendsto (fun L : ℝ => (L^A)^2 * (4 * (8*L^3*(L^A)^2/L^α)^k)) atTop (𝓝 0) := by
  have lim (a C : ℝ) (ha : a < 0) : Tendsto (fun L : ℝ => C * L^a) atTop (𝓝 0) := by
    simpa only [neg_neg,mul_zero] using (tendsto_rpow_neg_atTop (neg_pos.mpr ha)).const_mul C
  constructor
  · apply (lim (2*A+(3-2*A)*k) (2*16^k) kept).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hl
    have e1 : (L^A)^2 = L^(2*A) := by rw [← rpow_natCast (L^A) 2,← rpow_mul hl.le]; congr 1; push_cast; ring
    have e2 : L^3 / L^(2*A) = L^(3-2*A) := by rw [rpow_sub hl]; norm_num
    rw [e1, mul_div_assoc,e2,mul_pow,← rpow_natCast (L^(3-2*A)) k,← rpow_mul hl.le,rpow_add hl]; ring
  · apply (lim (2*A+(3+2*A-α)*k) (4*8^k) drop).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hl
    have e1 : (L^A)^2 = L^(2*A) := by rw [← rpow_natCast (L^A) 2,← rpow_mul hl.le]; congr 1; push_cast; ring
    have e2 : L^3 * L^(2*A) / L^α = L^(3+2*A-α) := by rw [rpow_sub hl, rpow_add hl]; norm_num
    rw [e1, mul_assoc (8:ℝ),mul_div_assoc,e2,mul_pow,← rpow_natCast (L^(3+2*A-α)) k,← rpow_mul hl.le,rpow_add hl]; ring

/-- One and the same eight-fold smoothed window works for both discards. -/
theorem eight_margins {A α : ℝ} (ha : 10 ≤ A) (hα : 3*A+4 ≤ α) :
    Tendsto (fun L : ℝ => (L^A)^2 * (2 * (16*L^3/(L^A)^2)^8)) atTop (𝓝 0) ∧
    Tendsto (fun L : ℝ => (L^A)^2 * (4 * (8*L^3*(L^A)^2/L^α)^8)) atTop (𝓝 0) :=
  extraction_margins A α 8 (by push_cast; linarith) (by push_cast; linarith)

/-- After dividing by `δ=L^(-b)`, both errors in `common_grid` tend to zero.
Here `2π < 8`, `n≥1`, `|h| ≤ L^(4A)`, `q≥L^M`, and
`J≥L^(2b+20)`. Use `radius_width_ratio` for the grid numerator. -/
theorem common_margin {A b M : ℝ} (k : ℕ) (hb : 0 ≤ b) (gap : 4*A+b < M) :
    Tendsto (fun L : ℝ => (8*L^(4*A)/L^M +
      (16*(L^3+(k:ℝ))+8*k+9)/L^(2*b+20)) / L^(-b)) atTop (𝓝 0) := by
  have lim (C a : ℝ) (ha : a < 0) : Tendsto (fun L : ℝ => C * L^a) atTop (𝓝 0) := by
    simpa only [neg_neg,mul_zero] using (tendsto_rpow_neg_atTop (neg_pos.mpr ha)).const_mul C
  have h := (lim 8 (4*A-M-(-b)) (by linarith)).add
    ((lim 16 (3-(2*b+20)-(-b)) (by linarith)).add (lim (24*k+9) (0-(2*b+20)-(-b)) (by linarith)))
  simp only [add_zero] at h
  apply h.congr'; filter_upwards [eventually_gt_atTop (0:ℝ)] with L hl
  simp only [rpow_sub hl,rpow_zero]
  norm_num only [rpow_ofNat]; ring

end
end Erdos970.Research.ClassSmooth126
