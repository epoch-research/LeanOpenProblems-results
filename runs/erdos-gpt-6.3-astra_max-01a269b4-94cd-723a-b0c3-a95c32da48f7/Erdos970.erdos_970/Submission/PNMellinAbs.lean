import Submission.PNDef

/-!
# Convergence and the absolute estimate for the smoothed Perron formula

The logarithm in `Small` can be absorbed by half of the distance of the
line of integration to `re s = 1`. The resulting zeta majorant is independent
of both the sequence and the height on the line.
-/

set_option autoImplicit false
noncomputable section
namespace E970.PN
open Filter Real Topology

namespace MellinPerron

theorem line_re (c t : ℝ) : (Line c t).re = c := by simp [Line]

theorem line_continuous (c : ℝ) : Continuous (Line c) := by
  unfold Line
  fun_prop

variable {a : ℕ → ℂ} {s : ℂ} {b : ℝ}

private lemma term_majorant (ha : Small a) (hb : 0 < b) (hs : s.re = 1 + b + b)
    (n : ℕ) : ‖LSeries.term a s n‖ ≤ (1 + 1 / b) * (1 / (n : ℝ) ^ (1 + b)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.term_zero, norm_zero]
    positivity
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have h : ‖a n‖ ≤ (1 + 1 / b) * (n : ℝ) ^ b := calc
    _ ≤ 1 + log (n : ℝ) := ha n (Nat.pos_of_ne_zero hn)
    _ ≤ (n : ℝ) ^ b + (n : ℝ) ^ b / b :=
      add_le_add (one_le_rpow hn' hb.le) (log_le_rpow_div hn₀.le hb)
    _ = _ := by ring
  rw [LSeries.norm_term_eq, if_neg hn, hs, rpow_add hn₀ (1 + b) b]
  calc
    _ ≤ ((1 + 1 / b) * (n : ℝ) ^ b) / ((n : ℝ) ^ (1 + b) * (n : ℝ) ^ b) := by
      gcongr
    _ = _ := by
      rw [mul_div_mul_right _ _ (rpow_pos_of_pos hn₀ b).ne']
      ring

private lemma majorant_summable (hb : 0 < b) :
    Summable (fun n : ℕ ↦ (1 + 1 / b) * (1 / (n : ℝ) ^ (1 + b))) :=
  (summable_one_div_nat_rpow.mpr (lt_add_of_pos_right 1 hb)).mul_left _

theorem summable_term (ha : Small a) (hs : 1 < s.re) : Summable (LSeries.term a s) := by
  have hb : 0 < (s.re - 1) / 2 := by linarith
  exact (majorant_summable hb).of_norm_bounded (term_majorant ha hb (by ring))

private lemma line_continuous_LSeries (ha : Small a) {c : ℝ} (hc : 1 < c) :
    Continuous (fun t ↦ LSeries a (Line c t)) := by
  have h : LSeries.abscissaOfAbsConv a ≤ ((1 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ hy ↦ summable_term ha hy
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have ht : LSeries.abscissaOfAbsConv a < (Line c t).re :=
    lt_of_le_of_lt h (EReal.coe_lt_coe_iff.mpr (by rwa [line_re]))
  exact (LSeries_hasDerivAt ht).continuousAt.comp (line_continuous c).continuousAt

private lemma norm_LSeries_le (ha : Small a) (hb : 0 < b) (hs : s.re = 1 + b + b) :
    ‖LSeries a s‖ ≤ (1 + 1 / b) * ∑' n : ℕ, 1 / (n : ℝ) ^ (1 + b) := by
  have H := (summable_term ha (s := s) (by linarith)).norm
  unfold LSeries
  rw [← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm H).trans (H.tsum_le_tsum (term_majorant ha hb hs)
    (majorant_summable hb))

/-- Bound the zeta majorant using its residue at one. -/
private lemma eventually_zeta_bound :
    ∀ᶠ u : ℝ in atTop, (∑' n : ℕ, 1 / (n : ℝ) ^ (1 + 1 / (2 * u))) ≤ 4 * u := by
  have h : Tendsto (fun u : ℝ ↦ 1 + 1 / (2 * u)) atTop (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h' : Tendsto (fun u : ℝ ↦ 1 / (2 * u)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
      simpa only [add_zero] using (tendsto_const_nhds (x := 1)).add h'
    · filter_upwards [eventually_gt_atTop 0] with u hu
      change (1 : ℝ) < 1 + 1 / (2 * u)
      exact lt_add_of_pos_right _ (by positivity)
  filter_upwards [(tendsto_sub_mul_tsum_nat_rpow.comp h).eventually_lt_const
    (show (1 : ℝ) < 2 by norm_num), eventually_gt_atTop 0] with u hZ hu
  simp only [Function.comp_apply, add_sub_cancel_left] at hZ
  exact le_of_lt (lt_of_mul_lt_mul_left (hZ.trans_eq (show (2 : ℝ) =
    (1 / (2 * u)) * (4 * u) by field_simp; ring)) (by positivity))

end MellinPerron

open MellinPerron

theorem abs_bound : AbsBound := by
  filter_upwards [eventually_zeta_bound, eventually_ge_atTop 4] with u hZ hu
  have hu₀ : 0 < u := by linarith
  intro a ha
  refine ⟨fun t ↦ ?_, line_continuous_LSeries ha (lt_add_of_pos_right _ (by positivity))⟩
  have hb : 0 < 1 / (2 * u) := by positivity
  apply (norm_LSeries_le ha hb (s := Line (1 + 1 / u) t) (by
    rw [line_re]; field_simp; ring)).trans
  calc
    _ ≤ (1 + 1 / (1 / (2 * u))) * (4 * u) := by gcongr
    _ = (1 + 2 * u) * (4 * u) := by simp
    _ ≤ 3 * u * (4 * u) := by gcongr; linarith
    _ = 12 * u^2 := by ring
    _ ≤ u^2 * u^2 := by gcongr; nlinarith
    _ = u^4 := by ring

end E970.PN
