import Submission.PNDef
import Submission.PNRegIntegral

/-!
# Uniform near-line estimates for regularized Dirichlet L-functions

Absolute convergence gives a small bound on a disk of radius `1/T` just to
the right of the line `Re s = 1`. On the concentric disk of radius `1/2`
the integral representation gives a polynomial bound. To pass between them,
apply the maximum modulus principle to `F(z) / (z-c)^m` on the annulus,
with `m = 2*k`. The cost of enlarging the small disk by a fixed factor is
then bounded in terms of `k` alone. Cauchy's estimate controls the derivative.
-/

set_option autoImplicit false
noncomputable section
namespace E970.PN
open Filter Topology Complex DirichletCharacter Metric
namespace Reg

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Compare the absolutely convergent series with the real zeta series. -/
private lemma norm_L_le {σ : ℝ} (hσ : 1 < σ) {s : ℂ} (hs : σ ≤ s.re) :
    ‖χ.LFunction s‖ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ σ := by
  have h : Summable (LSeries.term (fun n : ℕ ↦ χ n) s) :=
    ZMod.LSeriesSummable_of_one_lt_re χ (hσ.trans_le hs)
  rw [LFunction_eq_LSeries χ (hσ.trans_le hs), LSeries]
  refine (norm_tsum_le_tsum_norm h.norm).trans (h.norm.tsum_le_tsum (fun n ↦ ?_)
    (Real.summable_one_div_nat_rpow.mpr hσ))
  rw [LSeries.norm_term_eq]
  split
  · positivity
  · next hn =>
    have hn' := Nat.pos_of_ne_zero hn
    exact div_le_div₀ zero_le_one (norm_le_one χ _) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn') hs)

/-- The zeta residue gives `O(T)` here, with room to spare. -/
private lemma small_right : ∀ᶠ T : ℝ in atTop, ∀ q : ℕ, [NeZero q] →
    ∀ χ : DirichletCharacter ℂ q, ∀ s : ℂ, 1 + 1/T ≤ s.re → ‖regular χ s‖ ≤ T^2 := by
  have ht : Tendsto (fun T : ℝ ↦ 1 + 1/T) atTop (𝓝[>] 1) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa only [one_div, add_zero] using
        (tendsto_const_nhds (x := (1:ℝ))).add (tendsto_inv_atTop_zero (𝕜 := ℝ))
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
      exact lt_add_of_pos_right _ (by positivity : 0 < 1/T)
  filter_upwards [eventually_ge_atTop (3:ℝ),
    (tendsto_sub_mul_tsum_nat_rpow.comp ht).eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))]
    with T hT hsum
  intro q _ χ s hs
  have hT₀ : 0 < T := by linarith
  have hr : 0 < 1/T := by positivity
  have hσ : 1 < 1 + 1/T := by linarith
  have hs' : 1 < s.re := hσ.trans_le hs
  have hn : s ≠ 1 := by rintro rfl; simp at hs'
  have hL : ‖χ.LFunction s‖ ≤ T * 2 := by
    refine (norm_L_le χ hσ hs).trans ?_
    simp only [Function.comp_apply, add_sub_cancel_left, one_div, inv_mul_lt_iff₀ hT₀] at hsum
    simpa only [one_div] using hsum.le
  have hp : ‖pole χ / (s - 1)‖ ≤ T := by
    have h : 1/T ≤ ‖s - 1‖ := by
      have := re_le_norm (s - 1)
      rw [sub_re, one_re] at this
      linarith
    rw [norm_div]
    exact (div_le_div₀ zero_le_one (norm_pole χ) hr h).trans_eq (one_div_one_div _)
  rw [eq_sub_iff_add_eq.mpr (regular_eq χ s (zero_lt_one.trans hs') hn).symm]
  exact (norm_sub_le _ _).trans (by nlinarith)

/-- On an annulus a majorant `C * ‖z-c‖^m` need only be checked on the two circles. -/
private lemma annulus {F : ℂ → ℂ} {c : ℂ} {r R C : ℝ} (m : ℕ) (hr : 0 < r)
    (hd : ∀ w : ℂ, ‖w-c‖ ≤ R → DifferentiableAt ℂ F w)
    (hi : ∀ w : ℂ, ‖w-c‖ = r → ‖F w‖ ≤ C * r^m)
    (ho : ∀ w : ℂ, ‖w-c‖ = R → ‖F w‖ ≤ C * R^m)
    {z : ℂ} (hz : r ≤ ‖z-c‖) (hz' : ‖z-c‖ ≤ R) : ‖F z‖ ≤ C * ‖z-c‖^m := by
  let U := (fun w : ℂ ↦ ‖w-c‖) ⁻¹' Set.Icc r R
  let G := fun w : ℂ ↦ F w / (w-c)^m
  have hc : Continuous (fun w : ℂ ↦ ‖w-c‖) := by fun_prop
  have hU : IsClosed U := isClosed_Icc.preimage hc
  have hb : Bornology.IsBounded U := by
    refine (isBounded_closedBall (x := c) (r := R)).subset fun w hw ↦ ?_
    rw [mem_closedBall, dist_eq_norm]
    exact hw.2
  have hg : DifferentiableOn ℂ G (closure U) := by
    rw [hU.closure_eq]
    intro w hw
    have hn : w - c ≠ 0 := norm_pos_iff.mp (hr.trans_le hw.1)
    exact ((hd w hw.2).div ((differentiableAt_id.sub_const c).pow m)
      (pow_ne_zero _ hn)).differentiableWithinAt
  have iff_le (w : ℂ) (hw : w ∈ U) : ‖G w‖ ≤ C ↔ ‖F w‖ ≤ C * ‖w-c‖^m := by
    unfold G
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (hr.trans_le hw.1) m)]
  rw [← iff_le z ⟨hz, hz'⟩]
  refine norm_le_of_forall_mem_frontier_norm_le hb hg.diffContOnCl (fun w hw ↦ ?_)
    (subset_closure ⟨hz, hz'⟩)
  rw [iff_le w (hU.frontier_subset hw)]
  have he : ‖w-c‖ ∈ frontier (Set.Icc r R) := hc.frontier_preimage_subset _ hw
  rw [frontier_Icc (hz.trans hz'), Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with he|he
  · rw [he]; exact hi w he
  · rw [he]; exact ho w he

/-- With an outer bound of order `T^m`, use the preceding lemma with `C = T² * T^m`.
The constants depending on `m` are absorbed by taking `T` sufficiently large. -/
private lemma interpolate {F : ℂ → ℂ} {c : ℂ} {T : ℝ} {m : ℕ}
    (hT : 8 ≤ T) (hm : 31 * (2:ℝ)^m ≤ T) (hm' : (4:ℝ)^m ≤ T)
    (hd : ∀ w : ℂ, ‖w-c‖ ≤ 1/2 → DifferentiableAt ℂ F w)
    (hi : ∀ w : ℂ, ‖w-c‖ = 1/T → ‖F w‖ ≤ T^2)
    (ho : ∀ w : ℂ, ‖w-c‖ = 1/2 → ‖F w‖ ≤ 31 * T^m)
    {z : ℂ} (hz : 1/T ≤ ‖z-c‖) (hz' : ‖z-c‖ ≤ 4 * (1/T)) : ‖F z‖ ≤ T^3 := by
  have ht : 0 < T := by linarith
  have hR : ‖z-c‖ ≤ 1/2 := by linarith [one_div_le_one_div_of_le (by norm_num) hT]
  have hlo (w : ℂ) (hw : ‖w-c‖ = 1/T) : ‖F w‖ ≤ T^2 * T^m * (1/T)^m := by
    refine (hi w hw).trans_eq ?_
    rw [mul_assoc, ← mul_pow, mul_one_div_cancel ht.ne', one_pow, mul_one]
  have hup (w : ℂ) (hw : ‖w-c‖ = 1/2) : ‖F w‖ ≤ T^2 * T^m * (1/2)^m := by
    refine (ho w hw).trans ?_
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity : (0:ℝ) < 2^m),
      mul_right_comm 31]
    exact mul_le_mul_of_nonneg_right (hm.trans (by nlinarith)) (by positivity)
  calc
    _ ≤ T^2 * T^m * ‖z-c‖^m := annulus m (by positivity) hd hlo hup hz hR
    _ ≤ T^2 * T^m * (4 * (1/T))^m := by gcongr
    _ = T^2 * 4^m := by
      rw [mul_assoc, ← mul_pow, mul_left_comm T, mul_one_div_cancel ht.ne', mul_one]
    _ ≤ T^2 * T := by gcongr
    _ = T^3 := by ring

/-- Near each point of interest the estimate holds on a whole disk, so we can
also bound the derivative. Shift by three radii to place the inner circle
entirely in the region of absolute convergence. -/
private lemma regular_disk (k : ℕ) : ∀ᶠ T : ℝ in atTop,
    ∀ q : ℕ, [NeZero q] → (q:ℝ) ≤ T^k → ∀ χ : DirichletCharacter ℂ q,
      ∀ s : ℂ, |s.re-1| ≤ 1/T → |s.im| ≤ T^k → ∀ z : ℂ, ‖z-s‖ ≤ 1/T →
        DifferentiableAt ℂ (regular χ) z ∧ ‖regular χ z‖ ≤ T^3 := by
  filter_upwards [small_right, eventually_ge_atTop (8:ℝ),
    eventually_ge_atTop (31 * (2:ℝ)^(k+k)), eventually_ge_atTop ((4:ℝ)^(k+k))]
    with T hsmall hT hm hm'
  intro q _ hq χ s hs hs' z hz
  let r := 1/T
  let c := s + ((3*r : ℝ) : ℂ)
  have hT₀ : 0 < T := by linarith
  have hr : 0 < r := one_div_pos.mpr hT₀
  have hr' : r ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) hT
  have hK : 1 ≤ T^k := one_le_pow₀ (by linarith)
  have hcre : c.re = s.re + 3*r := by simp [c]
  have hci : |c.im| ≤ T^k := by simpa [c] using hs'
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp (show |s.re-1| ≤ r from hs)
  have hc : 1 + 2*r ≤ c.re := by linarith
  have hcn : ‖c‖ ≤ 2 + T^k := by
    refine (norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ hci)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hhalf (w : ℂ) (hw : ‖w-c‖ ≤ 1/2) : 1/2 ≤ w.re := by
    have h := (abs_le.mp ((abs_re_le_norm _).trans hw)).1
    rw [sub_re] at h
    linarith
  have hd (w : ℂ) (hw : ‖w-c‖ ≤ 1/2) : DifferentiableAt ℂ (regular χ) w :=
    regular_diff χ w (lt_of_lt_of_le (by norm_num) (hhalf w hw))
  have hi (w : ℂ) (hw : ‖w-c‖ = 1/T) : ‖regular χ w‖ ≤ T^2 := by
    have h := (abs_le.mp ((abs_re_le_norm _).trans (show ‖w-c‖ ≤ r from hw.le))).1
    rw [sub_re] at h
    exact hsmall q χ w (show 1 + r ≤ w.re by linarith)
  have ho (w : ℂ) (hw : ‖w-c‖ = 1/2) : ‖regular χ w‖ ≤ 31 * T^(k+k) := by
    have hw₁ := hhalf w hw.le
    have hw₂ : ‖w‖ ≤ 5 * T^k := by linarith [norm_le_norm_sub_add w c]
    calc
      _ ≤ 1 + ‖w‖ * (3 * q / w.re) := norm_regular χ w (by linarith)
      _ ≤ 1 + (5 * T^k) * (3 * T^k / (1/2)) := by gcongr
      _ ≤ 31 * T^(k+k) := by
        rw [pow_add]
        linarith [one_le_mul_of_one_le_of_one_le hK hK]
  have hsc : ‖s-c‖ = 3*r := by
    rw [show s-c = -((3*r : ℝ) : ℂ) by unfold c; ring, norm_neg, norm_real,
      Real.norm_of_nonneg (by positivity)]
  change ‖z-s‖ ≤ r at hz
  have hz₁ : r ≤ ‖z-c‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub s z c
    rw [norm_sub_rev s z] at this
    linarith
  have hz₂ : ‖z-c‖ ≤ 4*r := by linarith [norm_sub_le_norm_sub_add_norm_sub z s c]
  exact ⟨hd z (by linarith), interpolate hT hm hm' hd hi ho hz₁ hz₂⟩

end Reg
/-- Uniform small values and derivatives for the regular parts of all the L-functions. -/
theorem reg_bound : RegBound := by
  intro k
  filter_upwards [Reg.regular_disk k, eventually_ge_atTop (1:ℝ)] with T hb hT
  intro q _ hq χ
  refine ⟨Reg.regular χ, Reg.regular_eq χ, Reg.regular_diff χ, ?_⟩
  intro s hs hs'
  have hr : 0 < 1/T := one_div_pos.mpr (zero_lt_one.trans_le hT)
  have h := hb q hq χ s hs hs'
  constructor
  · exact (h s (by simpa using hr.le)).2.trans (pow_le_pow_right₀ hT (by decide))
  · have hd : DifferentiableOn ℂ (Reg.regular χ) (closedBall s (1/T)) := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      exact (h z hz).1.differentiableWithinAt
    have hc : ∀ z ∈ sphere s (1/T), ‖Reg.regular χ z‖ ≤ T^3 := by
      intro z hz
      rw [mem_sphere, dist_eq_norm] at hz
      exact (h z hz.le).2
    refine (norm_deriv_le_of_forall_mem_sphere_norm_le hr
      (hd.diffContOnCl_ball Set.Subset.rfl) hc).trans_eq ?_
    rw [div_eq_mul_inv, one_div, inv_inv, ← pow_succ]

end E970.PN
