import Submission.Proof.Profile4.Construct
import Submission.Proof.Profile4.Decay
import Submission.Proof.Profile4.Positive

/-!
# The signed derivatives of the delay profiles

The clamped mass difference `Raw.H` is a fixed point of `transfer`. Its boundary
values are positive, hence it is positive everywhere. Dividing both the profiles
and the signed derivatives by the same positive limit gives `G` and `Hc`.
-/

set_option autoImplicit false
noncomputable section
namespace Profile4
open Real Set Filter MeasureTheory
open scoped Topology

private lemma tendsto_zero_of_exp_bound {f : ℝ → ℝ} {C : ℝ}
    (h : ∀ x : ℝ, 1 ≤ x → |f x| ≤ C * Real.exp (-x)) : Tendsto f atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) _
    (show Tendsto (fun x : ℝ ↦ C * Real.exp (-x)) atTop (𝓝 0) by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx using h x hx

namespace Raw
variable (R : Raw)

private lemma cut_ge_two (b : Bool) : 2 ≤ cut b := by cases b <;> norm_num
private lemma lo_ge_one (b : Bool) : 1 ≤ lo b := by cases b <;> norm_num
private lemma lo_le_cut' (b : Bool) : lo b ≤ cut b := by cases b <;> norm_num
private lemma cut_sub_one' (b : Bool) : cut b - 1 = lo (!b) := by cases b <;> norm_num

theorem cont_H (b : Bool) : Continuous (R.H b) := by
  have hy : Continuous (fun x : ℝ ↦ max x (cut b)) := continuous_id.max continuous_const
  exact (continuous_const.mul hy).mul
    (((R.cont (!b)).comp (hy.sub continuous_const)).sub ((R.cont b).comp hy))

@[simp] theorem H_at_max (b : Bool) (x : ℝ) : R.H b (max x (cut b)) = R.H b x := by
  simp only [H, max_eq_left (le_max_right x (cut b))]

theorem H_of_cut_le (b : Bool) {x : ℝ} (hx : cut b ≤ x) :
    R.H b x = (if b then -1 else 1) * x * (R.g (!b) (x - 1) - R.g b x) := by
  rw [H, max_eq_left hx]

/-- The plateau heights do not depend on the arbitrary extension of `g` below one. -/
theorem H_of_le_cut (b : Bool) {x : ℝ} (hx : x ≤ cut b) :
    R.H b x = if b then 2 else 4 := by
  have hf : (2 : ℝ) * R.g false 2 = 0 := R.left false 2 (by norm_num) le_rfl
  have hF : (3 : ℝ) * R.g true 3 = 2 := R.left true 3 (by norm_num) le_rfl
  have h₁ : (1 : ℝ) * R.g true 1 = 2 := R.left true 1 le_rfl (by norm_num)
  rw [H, max_eq_right hx]
  cases b <;> norm_num <;> linarith

theorem hasDerivAt_H_of_lt_cut (b : Bool) {x : ℝ} (hx : x < cut b) : HasDerivAt (R.H b) 0 x := by
  apply (hasDerivAt_const x (if b then (2 : ℝ) else 4)).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hx] with y hy using R.H_of_le_cut b hy.le

/-- The loss of a unit shift and a linear factor in the definition of `H` is
absorbed by using the raw-profile estimate at exponent `|A| + 1`. -/
theorem H_decay (A : ℝ) : ∃ C ≥ (0 : ℝ), ∀ b (x : ℝ), 1 ≤ x →
    |R.H b x| ≤ C * Real.exp (-A * x) := by
  let q := |A|
  obtain ⟨C, hC, herr⟩ := (limitData R).decay (q + 1)
  let D := C * (Real.exp (q + 1) + 1)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D, hD, fun b x hx ↦ ?_⟩
  let y := max x (cut b)
  have hxy : x ≤ y := le_max_left ..
  have hy : 2 ≤ y := (cut_ge_two b).trans (le_max_right ..)
  have hshift : Real.exp (-(q + 1) * (y - 1)) = Real.exp (q + 1) * Real.exp (-(q + 1) * y) := by
    rw [← Real.exp_add]; congr 1; ring
  have hd : |R.g (!b) (y - 1) - R.g b y| ≤ D * Real.exp (-(q + 1) * y) := calc
    _ ≤ |R.g (!b) (y - 1) - (limitData R).c| + |(limitData R).c - R.g b y| := abs_sub_le ..
    _ ≤ C * Real.exp (-(q + 1) * (y - 1)) + C * Real.exp (-(q + 1) * y) := by
      rw [abs_sub_comm (limitData R).c]; exact add_le_add (herr _ _ (by linarith)) (herr _ _ (by linarith))
    _ = D * Real.exp (-(q + 1) * y) := by rw [hshift]; dsimp [D]; ring
  have henv : y * Real.exp (-(q + 1) * y) ≤ Real.exp (-A * x) := calc
    _ ≤ Real.exp y * Real.exp (-(q + 1) * y) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp y]) (Real.exp_pos _).le
    _ = Real.exp (-q * y) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-A * x) := by
      apply Real.exp_le_exp.mpr
      calc -q * y ≤ -q * x := mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr (abs_nonneg _))
           _ ≤ -A * x := mul_le_mul_of_nonneg_right (neg_le_neg (le_abs_self A)) (by linarith)
  have hsign : |(if b then (-1 : ℝ) else 1)| = 1 := by cases b <;> norm_num
  change |(if b then (-1 : ℝ) else 1) * y * (R.g (!b) (y - 1) - R.g b y)| ≤ _
  rw [abs_mul, abs_mul, hsign, one_mul, abs_of_nonneg (by linarith : 0 ≤ y)]
  calc _ ≤ y * (D * Real.exp (-(q + 1) * y)) := mul_le_mul_of_nonneg_left hd (by linarith)
       _ = D * (y * Real.exp (-(q + 1) * y)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left henv hD

/-- For *both* masses the primitive can start at 1. In particular the identity
for the upper mass holds through the junction at 3, not just to its right. -/
theorem mass_eq (b : Bool) {x : ℝ} (hx : 2 ≤ x) :
    x * R.g b x = (if b then 2 else 0) + ∫ t in (1 : ℝ)..(x - 1), R.g (!b) t := by
  have hf := R.eq_int false x hx
  norm_num at hf
  cases b with
  | false => simpa using hf
  | true =>
    have hm := Decay.mean_eq R hx
    simp only [Decay.h, intervalIntegral.integral_div, intervalIntegral.integral_add
      ((R.cont true).intervalIntegrable ..) ((R.cont false).intervalIntegrable ..)] at hm
    simp only [Bool.not_true, if_true]
    linarith only [hm, hf]

theorem hasDerivAt_mass (b : Bool) {x : ℝ} (hx : 2 < x) :
    HasDerivAt (fun t ↦ t * R.g b t) (R.g (!b) (x - 1)) x := by
  have hp : HasDerivAt (fun y : ℝ ↦ ∫ t in (1 : ℝ)..y, R.g (!b) t) (R.g (!b) (x - 1)) (x - 1) :=
    intervalIntegral.integral_hasDerivAt_right ((R.cont (!b)).intervalIntegrable ..)
      (R.cont (!b)).aestronglyMeasurable.stronglyMeasurableAtFilter (R.cont (!b)).continuousAt
  have hi : HasDerivAt (fun y : ℝ ↦ (if b then 2 else 0) + ∫ t in (1 : ℝ)..(y - 1), R.g (!b) t)
      (R.g (!b) (x - 1)) x := by
    simpa [Function.comp_def] using
      ((hp.comp x ((hasDerivAt_id x).sub_const 1)).const_add (if b then (2 : ℝ) else 0))
  apply hi.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy using R.mass_eq b hy.le

private lemma deriv_of_mass (b : Bool) {x v : ℝ} (hx : 0 < x)
    (hm : HasDerivAt (fun t ↦ t * R.g b t) v x) :
    HasDerivAt (R.g b) (x * (v - R.g b x) / x ^ 2) x := by
  rw [show x * (v - R.g b x) = v * x - (x * R.g b x) * 1 by ring]
  apply (hm.div (hasDerivAt_id x) hx.ne').congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with t ht
  change R.g b t = t * R.g b t / t
  exact (mul_div_cancel_left₀ _ ht.ne').symm

/-- The signed derivative formula includes `b = true, x = 3`. -/
theorem hasDerivAt_g (b : Bool) {x : ℝ} (hx : lo b < x) :
    HasDerivAt (R.g b) ((if b then -1 else 1) * R.H b x / x ^ 2) x := by
  have hx₀ : 0 < x := by linarith [lo_ge_one b]
  by_cases hc : cut b ≤ x
  · have h₂ : 2 < x := by cases b <;> norm_num at hx hc <;> linarith
    rw [R.H_of_cut_le b hc]
    convert R.deriv_of_mass b hx₀ (R.hasDerivAt_mass b h₂) using 1
    cases b <;> norm_num
  · cases b with
    | false => exact (hc hx.le).elim
    | true =>
      have h₁ : 1 < x := hx
      have h₃ : x < 3 := lt_of_not_ge hc
      have hm : HasDerivAt (fun t ↦ t * R.g true t) 0 x := by
        apply (hasDerivAt_const x (2 : ℝ)).congr_of_eventuallyEq
        filter_upwards [lt_mem_nhds h₁, gt_mem_nhds h₃] with t ht ht'
        exact R.left true t ht.le ht'.le
      have hval : x * R.g true x = 2 := R.left true x h₁.le h₃.le
      simpa [R.H_of_le_cut true h₃.le, mul_neg, hval] using R.deriv_of_mass true hx₀ hm

/-- The delayed ODE for the signed derivative. The derivative need not exist
at the cut itself (the function has a plateau to its left). -/
theorem hasDerivAt_H (b : Bool) {x : ℝ} (hx : cut b < x) :
    HasDerivAt (R.H b) (-x / (x - 1) ^ 2 * R.H (!b) (x - 1)) x := by
  have hprev : lo (!b) < x - 1 := by rw [← cut_sub_one']; linarith
  have hg : HasDerivAt (fun t ↦ R.g (!b) (t - 1))
      ((if !b then -1 else 1) * R.H (!b) (x - 1) / (x - 1) ^ 2) x := by
    simpa [Function.comp_def] using (R.hasDerivAt_g (!b) hprev).comp x ((hasDerivAt_id x).sub_const 1)
  have hm := R.hasDerivAt_mass b ((cut_ge_two b).trans_lt hx)
  have hd : HasDerivAt (fun t ↦ (if b then -1 else 1) * (t * R.g (!b) (t - 1) - t * R.g b t))
      (-x / (x - 1) ^ 2 * R.H (!b) (x - 1)) x := by
    apply ((((hasDerivAt_id x).mul hg).sub hm).const_mul (if b then (-1 : ℝ) else 1)).congr_deriv
    cases b <;> simp <;> ring
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with t ht
  rw [R.H_of_cut_le b ht.le]; ring

theorem tendsto_H (b : Bool) : Tendsto (R.H b) atTop (𝓝 0) := by
  obtain ⟨C, _, h⟩ := R.H_decay 1
  apply tendsto_zero_of_exp_bound (C := C)
  intro x hx; simpa using h b x hx

theorem integrableOn_H_Ici (b : Bool) {a : ℝ} (ha : 1 ≤ a) : IntegrableOn (R.H b) (Ici a) := by
  obtain ⟨C, _, h⟩ := R.H_decay 1
  apply integrableOn_of_exp_neg_bound (C := C) (R.cont_H b).continuousOn
  intro x hx; simpa using h b x (ha.trans hx)

theorem integrableOn_H (b : Bool) : IntegrableOn (R.H b) (Ici (lo b)) :=
  R.integrableOn_H_Ici b (lo_ge_one b)

/-- The transfer integrand is absolutely integrable on every tail starting at `a ≥ 1`. -/
theorem integrableOn_H_kernel (b : Bool) {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun u ↦ ((u + 1) / u ^ 2) * R.H b u) (Ici a) := by
  have hm : Measurable fun u : ℝ ↦ (u + 1) / u ^ 2 := by fun_prop
  apply (R.integrableOn_H_Ici b ha).bdd_mul (c := 2) hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := a))] with u hu
  have hu' : 1 ≤ u := ha.trans hu
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (u - 1)]

/-- Integrate the derivative of `-H b (u+1)` from the clamped lower endpoint to
infinity. Only continuity, not differentiability, is needed at that endpoint. -/
theorem H_fixed (b : Bool) (x : ℝ) : R.H b x = transfer b (R.H (!b)) x := by
  let a := max x (cut b) - 1
  have hcut : cut b ≤ max x (cut b) := le_max_right ..
  have ha : 1 ≤ a := by dsimp [a]; linarith [cut_ge_two b]
  have hc : Continuous (fun u : ℝ ↦ -R.H b (u + 1)) :=
    ((R.cont_H b).comp (continuous_id.add continuous_const)).neg
  have hd (u : ℝ) (hu : u ∈ Ioi a) : HasDerivAt (fun t : ℝ ↦ -R.H b (t + 1))
      (((u + 1) / u ^ 2) * R.H (!b) u) u := by
    have ht : cut b < u + 1 := by change max x (cut b) - 1 < u at hu; linarith
    apply (((R.hasDerivAt_H b ht).comp u ((hasDerivAt_id u).add_const 1)).neg).congr_deriv
    simp only [mul_one, add_sub_cancel_right]; ring
  have ht : Tendsto (fun u : ℝ ↦ -R.H b (u + 1)) atTop (𝓝 0) := by
    simpa using ((R.tendsto_H b).comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).neg
  have hft := integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt hd
    ((R.integrableOn_H_kernel (!b) ha).mono_set Ioi_subset_Ici_self) ht
  simpa only [transfer, integral_Ici_eq_integral_Ioi, a, sub_add_cancel, zero_sub, neg_neg,
    H_at_max] using hft.symm

/-- Strict positivity on the entire real line: use the two positive endpoint
values in the transfer theorem and evaluate at the clamp for points below it. -/
theorem H_pos (b : Bool) (x : ℝ) : 0 < R.H b x := by
  have hf : 0 < R.H false 2 := by rw [R.H_of_le_cut false (x := 2) (by norm_num)]; norm_num
  have ht : 0 < R.H true 1 := by rw [R.H_of_le_cut true (by norm_num)]; norm_num
  have h := positive_of_transfer R.cont_H R.integrableOn_H (fun d t _ ↦ R.H_fixed d t) hf ht
  simpa only [H_at_max] using h b (max x (cut b)) ((lo_le_cut' b).trans (le_max_right ..))

/-- Beyond its plateau, each signed derivative is strictly decreasing. -/
theorem H_strictAntiOn (b : Bool) : StrictAntiOn (R.H b) (Ici (cut b)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (R.cont_H b).continuousOn
  intro x hx
  rw [interior_Ici, mem_Ioi] at hx
  rw [(R.hasDerivAt_H b hx).deriv]
  have hx₂ := (cut_ge_two b).trans_lt hx
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (by linarith)))
    (R.H_pos (!b) _)

theorem H_antitone (b : Bool) : Antitone (R.H b) := by
  intro x y hxy
  rw [← R.H_at_max b x, ← R.H_at_max b y]
  exact (R.H_strictAntiOn b).antitoneOn (le_max_right x (cut b)) (le_max_right y (cut b))
    (max_le_max_right _ hxy)

/-- A global bound with the actual plateau heights. -/
theorem H_le_initial (b : Bool) (x : ℝ) : R.H b x ≤ if b then 2 else 4 := calc
  _ = R.H b (max x (cut b)) := (R.H_at_max b x).symm
  _ ≤ R.H b (cut b) := R.H_antitone b (le_max_right ..)
  _ = _ := R.H_of_le_cut b le_rfl

/-- The signed derivatives control the actual slopes with no unspecified constant. -/
theorem abs_deriv_g (b : Bool) {x : ℝ} (hx : lo b < x) :
    |deriv (R.g b) x| = R.H b x / x ^ 2 := by
  rw [(R.hasDerivAt_g b hx).deriv, abs_div, abs_mul, abs_of_pos (R.H_pos b x),
    abs_of_nonneg (sq_nonneg x)]
  cases b <;> norm_num

theorem abs_deriv_H (b : Bool) {x : ℝ} (hx : cut b < x) :
    |deriv (R.H b) x| = x / (x - 1) ^ 2 * R.H (!b) (x - 1) := by
  have hx₀ : 0 ≤ x := by linarith [cut_ge_two b]
  rw [(R.hasDerivAt_H b hx).deriv, abs_mul, abs_div, abs_neg, abs_of_nonneg hx₀,
    abs_of_nonneg (sq_nonneg _), abs_of_pos (R.H_pos (!b) _)]

theorem g_false_strictMonoOn : StrictMonoOn (R.g false) (Ici 2) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (R.cont false).continuousOn
  intro x hx
  rw [interior_Ici, mem_Ioi] at hx
  rw [(R.hasDerivAt_g false hx).deriv]
  simpa using div_pos (R.H_pos false x) (sq_pos_of_pos (by linarith : 0 < x))

theorem g_true_strictAntiOn : StrictAntiOn (R.g true) (Ici 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (R.cont true).continuousOn
  intro x hx
  rw [interior_Ici, mem_Ioi] at hx
  rw [(R.hasDerivAt_g true hx).deriv]
  simpa using div_neg_of_neg_of_pos (neg_neg_of_pos (R.H_pos true x)) (sq_pos_of_pos (by linarith : 0 < x))

theorem tendsto_g (b : Bool) : Tendsto (R.g b) atTop (𝓝 (limitData R).c) := by
  obtain ⟨C, _, h⟩ := (limitData R).decay 1
  have ht : Tendsto (fun x ↦ R.g b x - (limitData R).c) atTop (𝓝 0) := by
    apply tendsto_zero_of_exp_bound (C := C)
    intro x hx; simpa using h b x hx
  simpa using ht.add_const (limitData R).c

theorem g_of_le_cut (b : Bool) {x : ℝ} (hx : 1 ≤ x) (hc : x ≤ cut b) :
    R.g b x = (if b then 2 else 0) / x :=
  (eq_div_iff (zero_lt_one.trans_le hx).ne').2 ((mul_comm ..).trans (R.left b x hx hc))

/-- The first nonconstant piece of the lower profile, including both endpoints. -/
theorem g_lower_log {x : ℝ} (hx : 2 ≤ x) (hx' : x ≤ 4) :
    R.g false x = 2 * Real.log (x - 1) / x := by
  apply (eq_div_iff (by linarith : x ≠ 0)).2
  rw [mul_comm]
  calc
    _ = ∫ t in (1 : ℝ)..(x - 1), R.g true t := by simpa using R.mass_eq false hx
    _ = ∫ t in (1 : ℝ)..(x - 1), 2 * t⁻¹ := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by linarith : 1 ≤ x - 1)] at ht
      simpa [div_eq_mul_inv] using R.g_of_le_cut true ht.1 (by change t ≤ 3; linarith [ht.2])
    _ = 2 * Real.log (x - 1) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (by norm_num) (by linarith), div_one]

end Raw

/-- The common limiting value of the constructed raw profiles. -/
def c : ℝ := (limitData rawProfile).c

theorem c_pos : 0 < c := (limitData rawProfile).cpos

theorem half_le_c : 1 / 2 ≤ c := Decay.center_ge_half rawProfile

/-- The normalized lower (`false`) and upper (`true`) profiles, of common limit one. -/
def G (b : Bool) (x : ℝ) : ℝ := rawProfile.g b x / c

/-- Their clamped, positive signed derivatives, with the same normalization as `G`. -/
def Hc (b : Bool) (x : ℝ) : ℝ := rawProfile.H b x / c

theorem cont_G (b : Bool) : Continuous (G b) := (rawProfile.cont b).div_const c
theorem cont_Hc (b : Bool) : Continuous (Hc b) := (rawProfile.cont_H b).div_const c

theorem Hc_eq (b : Bool) (x : ℝ) : Hc b x = (if b then -1 else 1) * max x (cut b) *
    (G (!b) (max x (cut b) - 1) - G b (max x (cut b))) := by
  unfold Hc G Raw.H; ring

theorem Hc_of_le_cut (b : Bool) {x : ℝ} (hx : x ≤ cut b) :
    Hc b x = (if b then 2 else 4) / c := by rw [Hc, rawProfile.H_of_le_cut b hx]

theorem Hc_pos (b : Bool) (x : ℝ) : 0 < Hc b x := div_pos (rawProfile.H_pos b x) c_pos

theorem Hc_antitone (b : Bool) : Antitone (Hc b) := fun _ _ h ↦
  div_le_div_of_nonneg_right (rawProfile.H_antitone b h) c_pos.le

theorem Hc_strictAntiOn (b : Bool) : StrictAntiOn (Hc b) (Ici (cut b)) := fun _ hx _ hy h ↦
  (div_lt_div_iff_of_pos_right c_pos).2 (rawProfile.H_strictAntiOn b hx hy h)

theorem Hc_le_initial (b : Bool) (x : ℝ) : Hc b x ≤ (if b then 2 else 4) / c :=
  div_le_div_of_nonneg_right (rawProfile.H_le_initial b x) c_pos.le

theorem Hc_fixed (b : Bool) (x : ℝ) : Hc b x = transfer b (Hc (!b)) x := calc
  _ = transfer b (rawProfile.H (!b)) x / c := congrArg (· / c) (rawProfile.H_fixed b x)
  _ = _ := by simp only [transfer, Hc, ← mul_div_assoc, MeasureTheory.integral_div]

theorem hasDerivAt_G (b : Bool) {x : ℝ} (hx : lo b < x) :
    HasDerivAt (G b) ((if b then -1 else 1) * Hc b x / x ^ 2) x := by
  apply ((rawProfile.hasDerivAt_g b hx).div_const c).congr_deriv
  unfold Hc; ring

theorem hasDerivAt_Hc (b : Bool) {x : ℝ} (hx : cut b < x) :
    HasDerivAt (Hc b) (-x / (x - 1) ^ 2 * Hc (!b) (x - 1)) x := by
  apply ((rawProfile.hasDerivAt_H b hx).div_const c).congr_deriv
  unfold Hc; ring

theorem hasDerivAt_Hc_of_lt_cut (b : Bool) {x : ℝ} (hx : x < cut b) : HasDerivAt (Hc b) 0 x :=
  ((rawProfile.hasDerivAt_H_of_lt_cut b hx).div_const c).congr_deriv (zero_div _)

/-- The normalized mass-delay ODE, including the upper junction at 3. -/
theorem hasDerivAt_mass_G (b : Bool) {x : ℝ} (hx : 2 < x) :
    HasDerivAt (fun t ↦ t * G b t) (G (!b) (x - 1)) x := by
  simpa only [G, mul_div_assoc] using (rawProfile.hasDerivAt_mass b hx).div_const c

theorem mass_G_eq (b : Bool) {x : ℝ} (hx : 2 ≤ x) :
    x * G b x = (if b then 2 else 0) / c + ∫ t in (1 : ℝ)..(x - 1), G (!b) t := by
  simp only [G, ← mul_div_assoc, intervalIntegral.integral_div, ← add_div, rawProfile.mass_eq b hx]

theorem G_of_le_cut (b : Bool) {x : ℝ} (hx : 1 ≤ x) (hc : x ≤ cut b) :
    G b x = (if b then 2 else 0) / x / c := by rw [G, rawProfile.g_of_le_cut b hx hc]

theorem G_lower_log {x : ℝ} (hx : 2 ≤ x) (hx' : x ≤ 4) :
    G false x = 2 * Real.log (x - 1) / x / c := by rw [G, rawProfile.g_lower_log hx hx']

theorem G_false_strictMonoOn : StrictMonoOn (G false) (Ici 2) := fun _ hx _ hy h ↦
  (div_lt_div_iff_of_pos_right c_pos).2 (rawProfile.g_false_strictMonoOn hx hy h)

theorem G_true_strictAntiOn : StrictAntiOn (G true) (Ici 1) := fun _ hx _ hy h ↦
  (div_lt_div_iff_of_pos_right c_pos).2 (rawProfile.g_true_strictAntiOn hx hy h)

theorem G_decay (A : ℝ) : ∃ C ≥ (0 : ℝ), ∀ b (x : ℝ), 1 ≤ x →
    |G b x - 1| ≤ C * Real.exp (-A * x) := by
  obtain ⟨C, hC, h⟩ := (limitData rawProfile).decay A
  refine ⟨C / c, div_nonneg hC c_pos.le, fun b x hx ↦ ?_⟩
  rw [show G b x - 1 = (rawProfile.g b x - c) / c by rw [G, sub_div, div_self c_pos.ne'],
    abs_div, abs_of_pos c_pos]
  calc _ ≤ C * Real.exp (-A * x) / c := div_le_div_of_nonneg_right (h b x hx) c_pos.le
       _ = _ := by ring

theorem Hc_decay (A : ℝ) : ∃ C ≥ (0 : ℝ), ∀ b (x : ℝ), 1 ≤ x →
    |Hc b x| ≤ C * Real.exp (-A * x) := by
  obtain ⟨C, hC, h⟩ := rawProfile.H_decay A
  refine ⟨C / c, div_nonneg hC c_pos.le, fun b x hx ↦ ?_⟩
  rw [Hc, abs_div, abs_of_pos c_pos]
  calc _ ≤ C * Real.exp (-A * x) / c := div_le_div_of_nonneg_right (h b x hx) c_pos.le
       _ = _ := by ring

theorem tendsto_G (b : Bool) : Tendsto (G b) atTop (𝓝 1) := by
  have ht : Tendsto (G b) atTop (𝓝 (c / c)) := (rawProfile.tendsto_g b).div_const c
  rwa [div_self c_pos.ne'] at ht

theorem tendsto_Hc (b : Bool) : Tendsto (Hc b) atTop (𝓝 0) := by
  have ht : Tendsto (Hc b) atTop (𝓝 (0 / c)) := (rawProfile.tendsto_H b).div_const c
  rwa [zero_div] at ht

/- Bounds for the normalized ODEs. -/

theorem abs_deriv_G (b : Bool) {x : ℝ} (hx : lo b < x) :
    |deriv (G b) x| = Hc b x / x ^ 2 := by
  rw [(hasDerivAt_G b hx).deriv, abs_div, abs_mul, abs_of_pos (Hc_pos b x), abs_of_nonneg (sq_nonneg x)]
  cases b <;> norm_num

theorem abs_deriv_G_le (b : Bool) {x : ℝ} (hx : lo b < x) :
    |deriv (G b) x| ≤ ((if b then 2 else 4) / c) / x ^ 2 := by
  rw [abs_deriv_G b hx]; exact div_le_div_of_nonneg_right (Hc_le_initial b x) (sq_nonneg x)

theorem abs_deriv_Hc (b : Bool) {x : ℝ} (hx : cut b < x) :
    |deriv (Hc b) x| = x / (x - 1) ^ 2 * Hc (!b) (x - 1) := by
  have hx₀ : 0 ≤ x := by linarith [Raw.cut_ge_two b]
  rw [(hasDerivAt_Hc b hx).deriv, abs_mul, abs_div, abs_neg, abs_of_nonneg hx₀,
    abs_of_nonneg (sq_nonneg _), abs_of_pos (Hc_pos (!b) _)]

theorem abs_deriv_Hc_le (b : Bool) {x : ℝ} (hx : cut b < x) :
    |deriv (Hc b) x| ≤ x / (x - 1) ^ 2 * ((if !b then 2 else 4) / c) := by
  have hx₀ : 0 ≤ x := by linarith [Raw.cut_ge_two b]
  rw [abs_deriv_Hc b hx]
  exact mul_le_mul_of_nonneg_left (Hc_le_initial (!b) _) (div_nonneg hx₀ (sq_nonneg _))

theorem deriv_G_decay (A : ℝ) : ∃ C ≥ (0 : ℝ), ∀ b (x : ℝ), lo b < x →
    |deriv (G b) x| ≤ C * Real.exp (-A * x) := by
  obtain ⟨C, hC, h⟩ := Hc_decay A
  refine ⟨C, hC, fun b x hx ↦ ?_⟩
  have hx₁ := (Raw.lo_ge_one b).trans hx.le
  rw [abs_deriv_G b hx]
  exact (div_le_self (Hc_pos b x).le (one_le_pow₀ hx₁)).trans
    ((le_abs_self (Hc b x)).trans (h b x hx₁))

theorem deriv_Hc_decay (A : ℝ) : ∃ C ≥ (0 : ℝ), ∀ b (x : ℝ), cut b < x →
    |deriv (Hc b) x| ≤ C * Real.exp (-A * x) := by
  obtain ⟨C, hC, h⟩ := Hc_decay A
  refine ⟨2 * C * Real.exp A, by positivity, fun b x hx ↦ ?_⟩
  have hx₂ := (Raw.cut_ge_two b).trans_lt hx
  have hk : x / (x - 1) ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]; nlinarith [sq_nonneg (x - 2)]
  rw [abs_deriv_Hc b hx]
  calc
    _ ≤ 2 * (C * Real.exp (-A * (x - 1))) := mul_le_mul hk
      ((le_abs_self _).trans (h (!b) _ (by linarith))) (Hc_pos (!b) _).le (by norm_num)
    _ = _ := by rw [show -A * (x - 1) = A + -A * x by ring, Real.exp_add]; ring

/-- Quantitative comparison on a closed interval. In the coordinate `-1/x`,
the absolute slope of `G` lies between the endpoint values of `Hc`. -/
theorem G_increment_bounds (b : Bool) {s t : ℝ} (hs : lo b ≤ s) (hst : s ≤ t) :
    Hc b t * (s⁻¹ - t⁻¹) ≤ |G b t - G b s| ∧ |G b t - G b s| ≤ Hc b s * (s⁻¹ - t⁻¹) := by
  rcases hst.eq_or_lt with rfl | hst
  · simp
  have hs₀ := zero_lt_one.trans_le ((Raw.lo_ge_one b).trans hs)
  have hg : ContinuousOn (fun u : ℝ ↦ -u⁻¹) (Icc s t) :=
    (continuousOn_id.inv₀ (fun u hu ↦ (hs₀.trans_le hu.1).ne')).neg
  have hg' (u : ℝ) (hu : u ∈ Ioo s t) : HasDerivAt (fun v : ℝ ↦ -v⁻¹) (u ^ 2)⁻¹ u := by
    exact (hasDerivAt_inv (hs₀.trans hu.1).ne').neg.congr_deriv (neg_neg _)
  obtain ⟨u, hu, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (G b)
    (fun u ↦ (if b then -1 else 1) * Hc b u / u ^ 2) hst (cont_G b).continuousOn
    (fun _ hu ↦ hasDerivAt_G b (hs.trans_lt hu.1)) _ _ hg hg'
  have hd : 0 ≤ s⁻¹ - t⁻¹ := sub_nonneg.mpr (inv_anti₀ hs₀ hst.le)
  have hdiff : G b t - G b s = ((if b then -1 else 1) * Hc b u) * (s⁻¹ - t⁻¹) := by
    apply mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 2 (hs₀.trans hu.1).ne'))
    exact he.symm.trans (by ring)
  rw [hdiff, abs_mul, abs_mul, abs_of_nonneg hd, abs_of_pos (Hc_pos b u),
    show |(if b then (-1 : ℝ) else 1)| = 1 by cases b <;> norm_num, one_mul]
  exact ⟨mul_le_mul_of_nonneg_right (Hc_antitone b hu.2.le) hd,
    mul_le_mul_of_nonneg_right (Hc_antitone b hu.1.le) hd⟩

/-- An error bound directly in terms of the *local* signed derivative profile,
obtained by sending the right endpoint of `G_increment_bounds` to infinity. -/
theorem G_error_le_Hc_div (b : Bool) {s : ℝ} (hs : lo b ≤ s) : |G b s - 1| ≤ Hc b s / s := by
  have h : |1 - G b s| ≤ Hc b s * (s⁻¹ - 0) := by
    apply le_of_tendsto_of_tendsto ((tendsto_G b).sub_const (G b s)).abs
      ((tendsto_const_nhds.sub tendsto_inv_atTop_zero).const_mul (Hc b s))
    filter_upwards [eventually_ge_atTop s] with t ht using (G_increment_bounds b hs ht).2
  rwa [abs_sub_comm, sub_zero, ← div_eq_mul_inv] at h

/-- Control the drop in `Hc` on a whole interval by the delayed value at its left
endpoint. The estimate still applies when `s = cut b`. -/
theorem Hc_drop_le (b : Bool) {s t : ℝ} (hs : cut b ≤ s) (hst : s ≤ t) :
    Hc b s - Hc b t ≤ (s / (s - 1) ^ 2 * Hc (!b) (s - 1)) * (t - s) := by
  rcases hst.eq_or_lt with rfl | hst
  · simp
  have hs₂ := (Raw.cut_ge_two b).trans hs
  obtain ⟨u, hu, he⟩ := exists_deriv_eq_slope (Hc b) hst (cont_Hc b).continuousOn
    (fun _ hu ↦ (hasDerivAt_Hc b (hs.trans_lt hu.1)).differentiableAt.differentiableWithinAt)
  have hk : u / (u - 1) ^ 2 ≤ s / (s - 1) ^ 2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos (by linarith [hu.1])) (sq_pos_of_pos (by linarith))).2
    have hprod : 0 ≤ s * u - 1 := by
      nlinarith [mul_le_mul_of_nonneg_left hu.1.le (by linarith : 0 ≤ s), sq_nonneg (s - 2)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu.1.le) hprod]
  have hbound : |deriv (Hc b) u| ≤ s / (s - 1) ^ 2 * Hc (!b) (s - 1) := by
    rw [abs_deriv_Hc b (hs.trans_lt hu.1)]
    exact mul_le_mul hk (Hc_antitone (!b) (sub_le_sub_right hu.1.le 1)) (Hc_pos (!b) _).le
      (div_nonneg (by linarith) (sq_nonneg _))
  rw [he, abs_div, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Hc_antitone b hst.le)),
    abs_of_pos (sub_pos.mpr hst), div_le_iff₀ (sub_pos.mpr hst)] at hbound
  exact hbound

/-- The range bounds alone use only the method-of-steps construction. -/
theorem G_bounds (b : Bool) (x : ℝ) : 0 ≤ G b x ∧ G b x ≤ 2 / c :=
  ⟨div_nonneg (rawProfile_bounds b x).1 c_pos.le,
    div_le_div_of_nonneg_right (rawProfile_bounds b x).2 c_pos.le⟩

theorem Hc_le_eight (b : Bool) (x : ℝ) : Hc b x ≤ 8 := by
  apply (Hc_le_initial b x).trans ((div_le_iff₀ c_pos).2 ?_)
  cases b <;> norm_num <;> linarith [half_le_c]

/-- The canonical extension makes each `G` constant below its natural domain. -/
@[simp] theorem G_at_max_lo (b : Bool) (x : ℝ) : G b (max x (lo b)) = G b x := by
  rcases le_total (lo b) x with h | h
  · rw [max_eq_left h]
  rw [max_eq_right h, G, G, rawProfile_of_le_cut b (Raw.lo_le_cut' b),
    rawProfile_of_le_cut b (h.trans (Raw.lo_le_cut' b))]
  cases b with
  | false => simp
  | true => simp only [lo_true] at h ⊢; rw [max_eq_left h, max_self]

theorem G_false_monotone : Monotone (G false) := by
  intro x y hxy
  rw [← G_at_max_lo false x, ← G_at_max_lo false y]
  exact G_false_strictMonoOn.monotoneOn (le_max_right x 2) (le_max_right y 2) (max_le_max_right _ hxy)

theorem G_true_antitone : Antitone (G true) := by
  intro x y hxy
  rw [← G_at_max_lo true x, ← G_at_max_lo true y]
  exact G_true_strictAntiOn.antitoneOn (le_max_right x 1) (le_max_right y 1) (max_le_max_right _ hxy)

theorem G_false_lt_one (x : ℝ) : G false x < 1 := by
  let a := max x 2
  have ha : 2 ≤ a := le_max_right ..
  calc G false x = G false a := (G_at_max_lo false x).symm
       _ < G false (a + 1) := G_false_strictMonoOn ha (show 2 ≤ a + 1 by linarith) (by linarith)
       _ ≤ 1 := G_false_monotone.ge_of_tendsto (tendsto_G false) _

theorem one_lt_G_true (x : ℝ) : 1 < G true x := by
  let a := max x 1
  have ha : 1 ≤ a := le_max_right ..
  calc 1 ≤ G true (a + 1) := G_true_antitone.le_of_tendsto (tendsto_G true) _
       _ < G true a := G_true_strictAntiOn ha (show 1 ≤ a + 1 by linarith) (by linarith)
       _ = G true x := G_at_max_lo true x

theorem G_false_pos {x : ℝ} (hx : 2 < x) : 0 < G false x :=
  (G_bounds false 2).1.trans_lt (G_false_strictMonoOn (show (2 : ℝ) ≤ 2 from le_rfl) hx.le hx)

end Profile4
