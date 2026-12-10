import Submission.Proof.Near3.Global

/-! Laplace normalization for the mean of the linear-sieve profiles (Buchstab's function). -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace LSGlob
open MeasureTheory intervalIntegral Set Filter
open scoped Topology

/-- Laplace transform on the positive half-line starting at one. -/
def LT (g : ℝ → ℝ) (s : ℝ) := ∫x in Ioi (1:ℝ), Real.exp (-s*x)*g x
private def invG (x : ℝ) := (max 1 x)⁻¹
private lemma cont_invG : Continuous invG := (continuous_const.max continuous_id).inv₀ fun x =>
  (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left ..)).ne'
private lemma limG_bound {x : ℝ} (hx:1≤x) : |invG x|≤2 := by
  rw [invG,max_eq_right hx,abs_of_nonneg (by positivity)]
  linarith only [inv_le_one_of_one_le₀ hx]
private lemma omega_abs {x:ℝ} (hx:1≤x) : |omega x|≤2 := by rw [abs_of_nonneg (omega_bound hx).1]; exact (omega_bound hx).2

private lemma lap_int {g : ℝ→ℝ} (hg : Continuous g) (hb : ∀x:ℝ, 1≤x → |g x|≤2)
    {s:ℝ} (hs : 0< s) : IntegrableOn (fun x => Real.exp (-s*x)*g x) (Ioi 1) := by
  apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 1 |>.mul_const 2).mono' (by fun_prop)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hb x hx.le) (Real.exp_pos _).le

private lemma lap_1_int {s:ℝ} (hs : 0< s) : IntegrableOn (fun x:ℝ => x*Real.exp (-s*x)) (Ioi 1) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=1) (p:=1) (by norm_num) (by norm_num) hs
  simpa only [Real.rpow_one] using h.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1))

private lemma lapD {g : ℝ→ℝ} (hg : Continuous g) (hb : ∀x:ℝ, 1≤x → |g x|≤2)
    {s : ℝ} (hs : 0< s) :
    IntegrableOn (fun x => -(x*Real.exp (-s*x)*g x)) (Ioi 1) ∧
    HasDerivAt (LT g) (∫x in Ioi 1, -(x*Real.exp (-s*x)*g x)) s := by
  let F (z x : ℝ) := Real.exp (-z*x)*g x
  let F' (z x : ℝ) := -(x*Real.exp (-z*x)*g x)
  apply _root_.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict (Ioi 1)) (x₀:=s) (F:=F) (F':=F') (s:=Ioi (s/2)) (Ioi_mem_nhds (by linarith))
      (bound:=fun x:ℝ => x*Real.exp (-(s/2)*x)*2)
  · apply Filter.Eventually.of_forall; intro z; dsimp only [F]; fun_prop
  · exact lap_int hg hb hs
  · dsimp only [F']; fun_prop
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx z hz
    have hx' : 0≤x := le_trans zero_le_one hx.le
    dsimp only [F']; rw [norm_neg,Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg hx' (Real.exp_pos _).le)]
    gcongr
    · exact (show s/2<z from hz).le
    · exact hb x hx.le
  · exact (lap_1_int (half_pos hs)).mul_const _
  · apply Filter.Eventually.of_forall; intro x z _
    dsimp only [F,F']; convert ((hasDerivAt_id z).neg.mul_const x).exp.mul_const (g x) using 1 <;> first | rfl | (change -(x*Real.exp (-z*x)*g x) = Real.exp (-z*x)*(-1*x)*g x; ring)

private lemma lap_bound {g : ℝ→ℝ} (hg : Continuous g) (hb : ∀x:ℝ, 1≤x → |g x|≤2)
    {s:ℝ} (hs : 0< s) : |LT g s| ≤ 2*(Real.exp (-s)/s) := by
  have h0 := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 1
  calc |LT g s| ≤ ∫ x in Ioi 1, |Real.exp (-s*x)*g x| := by simpa only [LT,Real.norm_eq_abs] using! norm_integral_le_integral_norm (μ:=volume.restrict (Ioi 1)) (fun x:ℝ => Real.exp (-s*x)*g x)
       _ ≤ ∫ x in Ioi 1, Real.exp (-s*x)*2 := by
         apply integral_mono_ae ((lap_int hg hb hs).abs) (h0.mul_const _)
         filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
         rw [abs_mul,abs_of_pos (Real.exp_pos _)]
         exact mul_le_mul_of_nonneg_left (hb x hx.le) (Real.exp_pos _).le
       _ = _ := by rw [MeasureTheory.integral_mul_const,integral_exp_mul_Ioi (neg_lt_zero.mpr hs)]; ring_nf

private lemma tendsto_LT {g : ℝ→ℝ} (hg : Continuous g) (hb : ∀x:ℝ, 1≤x → |g x|≤2) :
    Tendsto (LT g) atTop (𝓝 0) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq, sub_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) (g:=fun s:ℝ => 2*(Real.exp (-s)/s)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs using lap_bound hg hb hs
  · convert (Real.tendsto_exp_neg_atTop_nhds_zero.mul (tendsto_inv_atTop_zero (𝕜:=ℝ))).const_mul 2 using 1 <;> simp [div_eq_mul_inv]

private lemma prod_omegaD {x : ℝ} (hx : 2<x) :
    HasDerivAt (fun x => x*omega x-1) (omega (x-1)) x := by
  have h := (integral_hasDerivAt_right (cont_omega.intervalIntegrable 1 (x-1))
    (cont_omega.stronglyMeasurableAtFilter ..) cont_omega.continuousAt).comp x ((hasDerivAt_id x).sub_const 1)
  have h' : HasDerivAt (fun u:ℝ => ∫v in (1:ℝ)..(u-1), omega v) (omega (x-1)) x := by
    simpa only [Function.comp_def, mul_one, id_eq] using h
  apply h'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with t ht
  rw [omega_eq ht.le]; ring

private lemma shift_int (s : ℝ) : (∫x in Ioi 2, omega (x-1)*Real.exp (-s*x)) =
    Real.exp (-s) * LT omega s := by
  have hh := (measurePreserving_add_right volume (-1:ℝ)).setIntegral_preimage_emb
    (measurableEmbedding_addRight _) (fun t:ℝ => Real.exp (-s*t)*omega t) (Ioi 1)
  have hpre : (fun x:ℝ => x + (-1)) ⁻¹' Ioi 1 = Ioi 2 := by ext x; change 1<x+(-1) ↔ 2<x; constructor <;> intro <;> linarith
  rw [hpre] at hh
  rw [LT,← hh,← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae; apply ae_of_all; intro x
  dsimp only
  rw [← mul_assoc,← Real.exp_add,show -s+ -s*(x+ -1)= -s*x by ring,sub_eq_add_neg]; ring

private lemma omega_deriv {s:ℝ} (hs : 0< s) :
    HasDerivAt (LT omega) (-(Real.exp (-s)/s) * (1+LT omega s)) s := by
  let v := fun x:ℝ => Real.exp (-s*x)
  let u := fun x:ℝ => x*omega x-1
  have hv : Continuous v := by dsimp [v]; fun_prop
  have hu : Continuous u := (continuous_id.mul cont_omega).sub continuous_const
  have hvd (x:ℝ) : HasDerivAt v ((-s)*v x) x := by
    convert ((hasDerivAt_id x).const_mul (-s)).exp using 1 <;> first | rfl | (dsimp [v]; ring)
  obtain ⟨hd,hω⟩ := lapD cont_omega (fun _ => omega_abs) hs
  rw [MeasureTheory.integral_neg] at hω
  have hJ : IntegrableOn (fun x => x*Real.exp (-s*x)*omega x) (Ioi 1) := by simpa only [Pi.neg_def,neg_neg] using hd.neg
  have hE : IntegrableOn v (Ioi 1) := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 1
  have hB : IntegrableOn (fun x => u x*v x) (Ioi 1) := by
    apply (hJ.sub hE).congr_fun _ measurableSet_Ioi; intro x _; dsimp [u,v]; ring
  have h12 : Ioi (2:ℝ) ⊆ Ioi 1 := Ioi_subset_Ioi (by norm_num)
  have hBD : IntegrableOn ((fun x => omega (x-1)) * v) (Ioi 2) := by
    apply ((hE.mono_set h12).mul_const 2).mono' ((cont_omega.comp (continuous_id.sub continuous_const)).mul hv).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul,abs_of_pos (Real.exp_pos _),mul_comm]
    change v x*|omega (x-1)| ≤ v x*2; gcongr; exact omega_abs (by linarith only [hx.out])
  have hBV : IntegrableOn (u*(fun x => (-s)*v x)) (Ioi 2) := by
    apply IntegrableOn.congr_fun ((hB.mono_set h12).const_mul (-s)) _ measurableSet_Ioi; intro x _; change (-s)*(u x*v x)=u x*((-s)*v x); ring
  have h2 : u 2 = 0 := by dsimp [u]; rw [omega_base (by norm_num) le_rfl]; norm_num
  have ht2 : Tendsto (u*v) (𝓝[>] 2) (𝓝 0) := by simpa only [Pi.mul_apply,h2,zero_mul] using (hu.mul hv).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=(2:ℝ)) (s:=Ioi 2))
  have hInf : Tendsto (u*v) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x:ℝ => x*Real.exp (-s*x)) atTop (𝓝 0) := by simpa only [Real.rpow_one] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 s hs
    have h0 : Tendsto v atTop (𝓝 0) := by simpa only [Real.rpow_zero,one_mul,v] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 s hs
    convert (h1.mul tendsto_omega).sub h0 using 1
    · ext x; dsimp [u,v]; ring
    · ring
  have hip := integral_Ioi_mul_deriv_eq_deriv_mul (u:=u) (v:=v) (a:=(2:ℝ))
    (fun _ hx => prod_omegaD hx) (fun x _ => hvd x) hBV hBD ht2 hInf
  have hscale : (∫x in Ioi 2, u x*((-s)*v x)) = (-s)*(∫x in Ioi 2, u x*v x) := by
    rw [← MeasureTheory.integral_const_mul]; apply MeasureTheory.integral_congr_ae; apply ae_of_all; intro x; ring
  simp only [hscale,zero_sub,neg_zero] at hip
  change _ = -∫x in Ioi 2, omega (x-1)*Real.exp (-s*x) at hip
  rw [shift_int] at hip
  have hsplit := integral_interval_add_Ioi hB (hB.mono_set h12)
  have hbase : (∫x in (1:ℝ)..2, u x*v x) = 0 := by
    calc _ = ∫ x in (1:ℝ)..2, (0:ℝ) := by
                apply intervalIntegral.integral_congr; intro x hx; rw [uIcc_of_le (by norm_num)] at hx; dsimp [u]; rw [omega_base hx.1 hx.2]; ring
         _ = 0 := by simp
  rw [hbase,zero_add] at hsplit
  rw [hsplit] at hip
  have hUv : (∫x in Ioi 1, u x*v x) = (∫x in Ioi 1, x*Real.exp (-s*x)*omega x) - ∫x in Ioi 1,v x := by
    rw [← MeasureTheory.integral_sub hJ hE]; apply MeasureTheory.integral_congr_ae; apply ae_of_all; intro x; dsimp [u,v]; ring
  have hvInt : (∫x in Ioi 1, v x) = Real.exp (-s)/s := by dsimp [v]; rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hs)]; ring_nf
  rw [hUv,hvInt] at hip
  convert hω using 1
  field_simp [hs.ne'] at hip ⊢; nlinarith only [hip]

private lemma recip_deriv {s:ℝ} (hs : 0< s) : HasDerivAt (LT invG) (-(Real.exp (-s)/s)) s := by
  obtain ⟨_,hd⟩ := lapD cont_invG (fun _ => limG_bound) hs
  convert hd using 1
  rw [MeasureTheory.integral_neg,neg_inj]
  calc Real.exp (-s)/s = ∫x in Ioi 1, Real.exp (-s*x) := by rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hs)]; ring_nf
       _ = ∫x in Ioi 1, x*Real.exp (-s*x)*invG x := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
          rw [invG,max_eq_right hx.le]; field_simp [((show (0:ℝ)<1 by norm_num).trans hx.out).ne']

private lemma lt_invG (s : ℝ) : LT invG s = ∫x in Ioi (1:ℝ), Real.exp (-s*x)/x := by
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  rw [invG,max_eq_right hx.le,div_eq_mul_inv]

/-- Exponential transform formula for Buchstab's function. -/
theorem laplace_omega {s : ℝ} (hs : 0< s) :
    1+LT omega s = Real.exp (∫x in Ioi (1:ℝ), Real.exp (-s*x)/x) := by
  let g (s:ℝ) := (1+LT omega s)*Real.exp (-(LT invG s))
  have hg (t:ℝ) (ht : 0<t) : HasDerivAt g 0 t := by
    convert ((omega_deriv ht).const_add 1).mul (recip_deriv ht).neg.exp using 1 <;> first | rfl | ring
  obtain ⟨C,hC⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero (s:=Ioi (0:ℝ)) isPreconnected_Ioi
    (fun x hx => (hg x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hg x hx).deriv)
  have hC' : Tendsto g atTop (𝓝 C) := tendsto_const_nhds.congr' (by filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht; exact (hC t ht).symm)
  have h1 : Tendsto g atTop (𝓝 1) := by
    simpa only [g,Function.comp_def,add_zero,neg_zero,Real.exp_zero,one_mul] using ((tendsto_LT cont_omega (fun _ => omega_abs)).const_add 1).mul
      ((Real.continuous_exp.tendsto _).comp (tendsto_LT cont_invG (fun _ => limG_bound)).neg)
  replace hC := hC s hs
  dsimp [g] at hC
  rw [tendsto_nhds_unique hC' h1, Real.exp_neg,← div_eq_mul_inv,div_eq_iff (Real.exp_pos _).ne',one_mul,lt_invG] at hC
  exact hC

private def kernel (s x : ℝ) := Real.exp (-x)*omega (1+x/s)
private lemma scaled_lt {s:ℝ} (hs : 0< s) :
    s*LT omega s = Real.exp (-s)*∫x in Ioi (0:ℝ), kernel s x := by
  have hscale := integral_comp_mul_left_Ioi' (kernel s) 0 hs
  rw [mul_zero,smul_eq_mul] at hscale
  have hshift := (measurePreserving_add_right volume (1:ℝ)).setIntegral_preimage_emb (measurableEmbedding_addRight _)
    (fun x:ℝ => Real.exp (-s*x)*omega x) (Ioi 1)
  have hpre : (fun x:ℝ => x+1) ⁻¹' Ioi 1 = Ioi 0 := by ext x; change 1<x+1 ↔ 0<x; constructor <;> intro <;> linarith
  rw [hpre] at hshift; rw [LT,←hshift,←hscale,mul_left_comm]
  congr 1; rw [←MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae; apply ae_of_all; intro x; dsimp [kernel]; rw [←mul_assoc,←Real.exp_add]
  rw [show -s*(x+1) = -s+ -(s*x) by ring,show s*x/s=x by field_simp [hs.ne'], add_comm x 1]

private lemma scaled_limit : Tendsto (fun s:ℝ => s*LT omega s) (𝓝[>] 0) (𝓝 constant) := by
  have hd : Tendsto (fun s:ℝ => ∫x in Ioi (0:ℝ), kernel s x) (𝓝[>] 0) (𝓝 (∫x in Ioi (0:ℝ), Real.exp (-x)*constant)) := by
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioi 0)) (fun x:ℝ => Real.exp (-x)*2)
    · apply Eventually.of_forall; intro s
      exact ((Real.continuous_exp.comp continuous_neg).mul (cont_omega.comp (continuous_const.add (continuous_id.div_const _)))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
      dsimp [kernel]; rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      gcongr; exact omega_abs (by simpa using div_nonneg hx.le (show 0< s from hs).le)
    · simpa only [neg_one_mul] using (integrableOn_exp_mul_Ioi (a:=-1) (by norm_num) 0).mul_const 2
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
      have h1 : Tendsto (fun s:ℝ => 1+x/s) (𝓝[>] 0) atTop := by
        simpa only [div_eq_mul_inv] using tendsto_atTop_add_const_left _ 1 ((tendsto_inv_nhdsGT_zero (𝕜:=ℝ)).const_mul_atTop (show 0<x from hx))
      exact (tendsto_omega.comp h1).const_mul _
  have hI : (∫x in Ioi (0:ℝ), Real.exp (-x)*constant) = constant := by
    rw [MeasureTheory.integral_mul_const]
    have h := integral_exp_mul_Ioi (a:=-1) (by norm_num) (0:ℝ)
    simp only [neg_one_mul,mul_zero,Real.exp_zero,div_neg,div_one,neg_neg] at h; rw [h,one_mul]
  rw [hI] at hd
  have he : Tendsto (fun s:ℝ => Real.exp (-s)) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun t:ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [Function.comp_def,neg_zero,Real.exp_zero] using (Real.continuous_exp.tendsto _).comp h.neg
  simpa using (he.mul hd).congr' (show (fun s:ℝ => Real.exp (-s)*∫x in Ioi (0:ℝ), kernel s x) =ᶠ[𝓝[>] 0] fun s:ℝ => s*LT omega s by
    filter_upwards [self_mem_nhdsWithin] with s hs; exact (scaled_lt hs).symm)

/-- Abel normalization of the limiting sieve profile. This characterization does not require
naming the reciprocal exponential Euler constant. -/
theorem laplace_limit : Tendsto (fun s:ℝ => s * Real.exp (∫x in Ioi (1:ℝ), Real.exp (-s*x)/x))
    (𝓝[>] 0) (𝓝 constant) := by
  have h0 : Tendsto (fun s:ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa only [zero_add] using (h0.add scaled_limit).congr' (show _ =ᶠ[𝓝[>] 0] (fun s:ℝ => s*Real.exp (∫x in Ioi (1:ℝ), Real.exp (-s*x)/x)) by
    filter_upwards [self_mem_nhdsWithin] with t ht; rw [←laplace_omega ht]; ring)

end LSGlob
#print axioms LSGlob.laplace_omega
#print axioms LSGlob.laplace_limit
