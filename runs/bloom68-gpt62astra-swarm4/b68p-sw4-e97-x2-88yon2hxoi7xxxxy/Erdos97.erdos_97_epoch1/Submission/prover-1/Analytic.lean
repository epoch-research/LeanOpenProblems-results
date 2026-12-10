import Submission.Core

/-! Analytic trigonometric flags and strict radial support in the shuffle lift. -/
namespace E97
open Real Filter Set Topology
private noncomputable def scaleK (u v e : ℝ) := Real.sqrt ((rad u e + rad v e + 1) / (32 * rad u e * rad v e))
noncomputable def angle (u v x e : ℝ) := 2 * Real.arcsin (e * x * scaleK u v e)
private theorem K_zero (u v : ℝ) : scaleK u v 0 = 1/2 := by
  unfold scaleK rad; norm_num [Real.sqrt_eq_iff_eq_sq]
private theorem K_der (u v : ℝ) : DifferentiableAt ℝ (scaleK u v) 0 := by
  unfold scaleK rad
  fun_prop (disch := norm_num)

theorem angle_lim (u v x : ℝ) : Tendsto (fun e : ℝ => angle u v x e / e) (𝓝[>] 0) (𝓝 x) := by
  let g := fun e : ℝ => e*x*scaleK u v e
  have hg : HasDerivAt g (x/2) 0 := by
    convert! (((hasDerivAt_id (0:ℝ)).mul_const x).mul (K_der u v).hasDerivAt) using 1 <;> simp [g,K_zero] <;> ring
  have h0 : g 0 = 0 := by simp [g]
  have ha : HasDerivAt Real.arcsin 1 (g 0) := by
    rw [h0]; simpa using (Real.hasDerivAt_arcsin (x:=0) (by norm_num) (by norm_num))
  have hd : HasDerivAt (angle u v x) x 0 := by
    convert! ((ha.comp 0 hg).const_mul 2) using 1 <;> simp [Function.comp_def,angle,g] <;> ring
  simpa [smul_eq_mul,angle,div_eq_mul_inv,mul_comm] using hd.tendsto_slope_zero_right

private theorem pos_rad (u : ℝ) : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < rad u e := by
  have h : Continuous (rad u) := by unfold rad; fun_prop
  exact (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt (by norm_num [rad])

theorem angle_law (u v x : ℝ) (h : x^2 = u+v) : ∀ᶠ e : ℝ in 𝓝[>] 0,
    (rad u e)^2 + (rad v e)^2 + 2*rad u e*rad v e*Real.cos (angle u v x e) = 1 := by
  let g := fun e : ℝ => e*x*scaleK u v e
  have hc : ContinuousAt g 0 := by dsimp [g]; exact (continuousAt_id.mul continuousAt_const).mul (K_der u v).continuousAt
  have hg : Tendsto g (𝓝[>] 0) (𝓝 0) := by simpa [g] using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) hc.tendsto)
  filter_upwards [hg.eventually_lt_const (by norm_num : (0:ℝ)<1), hg.eventually_const_lt (by norm_num : (-1:ℝ)<0), pos_rad u, pos_rad v] with e he hne hu hv
  have hc2 : Real.cos (angle u v x e) = 1-2*(g e)^2 := by
    rw [angle, Real.cos_two_mul']; have hh := Real.sin_sq_add_cos_sq (Real.arcsin (g e))
    rw [Real.sin_arcsin hne.le he.le] at hh
    change Real.cos (Real.arcsin (g e))^2 - Real.sin (Real.arcsin (g e))^2 = _
    rw [Real.sin_arcsin hne.le he.le]; linarith
  rw [hc2]; dsimp [g]; rw [mul_pow, scaleK, Real.sq_sqrt (by positivity),mul_pow,h]
  have hh : 8*(rad u e+rad v e-1)=(u+v)*e^2 := by simp [rad]; ring
  field_simp [hu.ne',hv.ne']; nlinarith [hh]

theorem rad_support (u v x : ℝ) (f : ℝ→ℝ) (hx : v-u < 2*x^2)
    (hf : Tendsto (fun e => f e/e) (𝓝[>] 0) (𝓝 x)) :
    ∀ᶠ e in 𝓝[>] 0, rad v e * Real.cos (f e) < rad u e := by
  have he : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  have hf0 : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have h := hf.mul he
    rw [mul_zero] at h; apply h.congr'
    filter_upwards [hp] with e he; field_simp
  have hsinc : Tendsto (fun e => sinc (f e/2)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_sinc.continuousAt.tendsto.comp (hf0.div_const 2))
  have hs : Tendsto (fun e => sin (f e/2)/e) (𝓝[>] 0) (𝓝 (x/2)) := by
    have h := hsinc.mul (hf.div_const 2); rw [one_mul] at h
    apply h.congr'; filter_upwards [hp] with e he; by_cases h0 : f e=0
    · simp [h0]
    · rw [sinc_of_ne_zero (div_ne_zero h0 (by norm_num))]; field_simp
  have hv : Tendsto (rad v) (𝓝[>] 0) (𝓝 (1/2 : ℝ)) := by
    have hc : Continuous (rad v) := by unfold rad; fun_prop
    simpa [rad] using (tendsto_nhdsWithin_of_tendsto_nhds (a:=0) (s:=Set.Ioi 0) hc.continuousAt.tendsto)
  have ht : Tendsto (fun e => rad v e * (2*(sin (f e/2)/e)^2)) (𝓝[>] 0) (𝓝 (x^2/4)) := by
    convert! hv.mul ((hs.pow 2).const_mul 2) using 1 <;> ring
  have hcmp : (v-u)/8 < x^2/4 := by linarith
  filter_upwards [ht.eventually_const_lt hcmp,hp] with e he ep
  have hc : cos (f e) = 1-2*(sin (f e/2))^2 := by
    calc cos (f e) = cos (2*(f e/2)) := by congr 1; ring
         _ = _ := by rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq (f e/2)]
  have h := mul_lt_mul_of_pos_right he (sq_pos_of_pos ep)
  change (v-u)/8*e^2 < rad v e * (2 * (sin (f e/2) / e)^2)*e^2 at h
  have heq : rad v e * (2 * (sin (f e/2) / e)^2)*e^2 = 2*rad v e*(sin (f e/2))^2 := by
    field_simp <;> ring
  rw [heq] at h; rw [hc]; have hr : rad v e - rad u e = (v-u)/8*e^2 := by unfold rad; ring
  linarith

end E97
