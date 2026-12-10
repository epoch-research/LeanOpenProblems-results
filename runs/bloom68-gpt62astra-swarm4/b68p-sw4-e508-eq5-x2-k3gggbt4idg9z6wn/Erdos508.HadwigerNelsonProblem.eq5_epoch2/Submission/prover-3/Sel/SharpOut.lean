import Submission.Sel.SharpHex

/-! The entire exterior piece is monochrome, including its thin curved sides. -/
namespace HNSel.Sharp
open Set Metric Filter ComplexConjugate
open scoped Topology
noncomputable section

lemma right_pos {f : ℝ → ℝ} {v : ℝ} (h : HasDerivAt f v 0) (hf : f 0=0) (hv : 0<v) : ∀ᶠ t in 𝓝[>] 0, 0<f t := by
  filter_upwards [h.tendsto_slope_zero_right.eventually (lt_mem_nhds hv),self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ht h₁
  change 0<t at h₁; simpa [hf,h₁] using ht
lemma gap_deriv {f : ℝ → ℂ} {v : ℂ} (h : HasDerivAt f v 0) (a : ℂ) :
    HasDerivAt (fun t => gap a (f t)) (2*dot v (f 0-a)) 0 := by
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (h.sub_const a)
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (h.sub_const a)
  convert (((hr.mul hr).add (hi.mul hi)).sub_const 1) using 1 <;> first | rfl | (simp [dot]; ring)

/-- The positively tilted diamond works throughout the upper half of the exterior sector. -/
lemma upper_local {s : Pure} {b : Bool} (hs : Switch s 0 b) {c : ℂ → Fin 3} (hc : ProperThree s.mask c) :
    ∀ᶠ h in 𝓝 (0:ℂ), Out h → 0≤h.im → ∀ᶠ q in 𝓝 (1+h), c q=c (1+h) := by
  let tip (t : ℝ) := 1+phase t*(zeta+omega)
  have tip₀ : tip 0 = omega*2 := by simp [tip]; apply Complex.ext <;> hex_coords
  have tipc : Continuous tip := by dsimp [tip]; fun_prop
  have hh : Tendsto (fun t => conj omega*tip t) (𝓝 0) (𝓝 2) := by
    have H : Continuous (fun t => conj omega*tip t) := by fun_prop
    simpa [tip₀,← mul_assoc,mul_comm (conj omega) omega,om_conj] using H.tendsto 0
  have hgap : HasDerivAt (fun t => gap 1 (conj omega*tip t)) (-R) 0 := by
    have H := gap_deriv (((ph_strict 0).hasDerivAt.mul_const (zeta+omega)).const_add 1 |>.const_mul (conj omega)) 1
    convert H using 1; simp only [ph_zero]; hex_coords; ring_nf; nlinarith [show R^3=R*3 by rw [pow_succ,Rsq]; ring]
  have hgap₀ : gap 1 (conj omega*tip 0) = 0 := by rw [tip₀,← mul_assoc,mul_comm (conj omega) omega,om_conj]; norm_num [gap]
  have hnegative := right_pos hgap.neg (congrArg Neg.neg hgap₀ |>.trans neg_zero) (by simpa using Rpos)
  have switch1 : Switch s sixth (!b) := by simpa using switch_next hs
  have switch2 : Switch s (sixth+sixth) b := by simpa using switch_next switch1
  have cusp' := hh.eventually (cusp switch1)
  have arc' (a : ℝ) : Tendsto (fun t : ℝ => a+t) (𝓝 0) (𝓝 a) := by simpa using (show Continuous (fun t : ℝ => a+t) by fun_prop).tendsto 0
  have pcos : ∀ᶠ t in 𝓝 (0:ℝ), 0 < Real.cos t - R*Real.sin t ∧ 0 < R*Real.cos t-Real.sin t ∧ 0<Real.cos t := by
    have H₁ : Continuous (fun t => Real.cos t-R*Real.sin t) := by fun_prop
    have H₂ : Continuous (fun t => R*Real.cos t-Real.sin t) := by fun_prop
    exact ((H₁.tendsto 0).eventually (lt_mem_nhds (by simp))).and (((H₂.tendsto 0).eventually (lt_mem_nhds (by simpa using Rpos))).and ((Real.continuous_cos.tendsto 0).eventually (lt_mem_nhds (by simp))))
  have joint := ((cusp'.and (((arc' sixth).eventually switch1).and (((arc' (sixth+sixth)).eventually switch2).and pcos))).filter_mono nhdsWithin_le_nhds).and (hnegative.and (Ioo_mem_nhdsGT Real.pi_pos))
  obtain ⟨t,⟨ht,ha,hb,hcos₁,hcos₂,hcos⟩,hg,ht',htp⟩ := joint.exists
  have ht₁ : tip t ∈ interior s.mask := by
    simpa only [ph_six,← mul_assoc,om_conj,one_mul] using ht (by simpa using hg)
  have hsin := Real.sin_pos_of_pos_of_lt_pi ht' htp
  let u := phase t*omega
  let v := phase t*zeta
  have pu : phase (sixth+t) = u := by rw [ph_add,ph_six,mul_comm]
  have pv : phase (sixth+sixth+t) = v := by rw [ph_add,ph_two,mul_comm]
  have ui : 0<u.im := by dsimp [u]; hex_coords; nlinarith [mul_pos Rpos hcos]
  have vi : 0<v.im := by dsimp [v]; hex_coords; linarith
  have du : 0<det (phase 0) (phase (sixth+t)) := by simpa [det,pu] using ui
  have dv : 0<det (phase 0) (phase (sixth+sixth+t)) := by simpa [det,pv] using vi
  have Mu := one_circle (b := b) (e := 1) (ha.1 (by linarith)) (a := 0) (by
    filter_upwards [hs] with u h hu; apply h.1; simpa only [one_mul,sub_zero,mul_pos_iff_of_pos_right du] using hu) du.ne'
  have Mv := one_circle (b := !b) (e := -1) (d := sixth+sixth+t) (by simpa using hb.1 (show sixth+sixth<sixth+sixth+t by linarith)) (a := 0) (by
    filter_upwards [hs] with u h hu; apply h.2; by_contra! hnon; nlinarith [mul_nonneg hnon dv.le]) dv.ne'
  rw [ph_zero,pu] at Mu; rw [ph_zero,pv] at Mv
  have atmark (w : ℂ) : Tendsto (fun h : ℂ => 1+h+w) (𝓝 0) (𝓝 (1+w)) := by simpa using (show Continuous (fun h : ℂ => 1+h+w) by fun_prop).tendsto 0
  have atTip : Tendsto (fun h : ℂ => 1+h+(v+u)) (𝓝 0) (𝓝 (tip t)) := by simpa [v,u,tip,mul_add] using atmark (v+u)
  let m := Real.sin t / 4
  have hm : 0< m := by dsimp [m]; positivity
  have hm' : m<1 := by dsimp [m]; linarith [Real.sin_le_one t]
  have hd : m<R := hm'.trans Rbounds.1
  have Ns : ∀ᶠ h : ℂ in 𝓝 0, |h.re| < m ∧ |h.im| < m := by
    have k (f : ℂ → ℝ) (hf : Continuous f) (hz : f 0=0) : ∀ᶠ h in 𝓝 0, |f h|< m := (hf.abs.tendsto 0).eventually (gt_mem_nhds (by simpa [hz] using hm))
    exact (k _ Complex.continuous_re rfl).and (k _ Complex.continuous_im rfl)
  filter_upwards [local_hex hs,(atmark u).eventually Mu,(atmark v).eventually Mv,atTip.eventually (isOpen_interior.mem_nhds ht₁),Ns] with h hp hu hv hw hsmall hO hy
  have N : Complex.normSq h ≤ m*(|h.re|+h.im) := by
    rw [Complex.normSq_apply]; have A := mul_le_mul_of_nonneg_right hsmall.1.le (abs_nonneg h.re)
    have B := mul_le_mul_of_nonneg_right ((abs_of_nonneg hy) ▸ hsmall.2.le) hy
    nlinarith [sq_abs h.re]
  have hx : 0<h.re := by by_contra! hh; rw [abs_of_nonpos hh] at N; nlinarith [hO.1,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hm'.le) hh,mul_nonneg (sub_nonneg.mpr hd.le) hy]
  rw [abs_of_pos hx] at N
  have gu : 0<gap 1 (1+h+u) := by
    rw [add_right_comm,gap_add _ _ _ (norm_one_iff_sq.mp (by simp [u,om_unit]))]
    have ure : 0<u.re := by dsimp [u]; hex_coords; linarith
    unfold dot; nlinarith [mul_pos hx ure,mul_nonneg hy ui.le,Complex.normSq_nonneg h]
  have gv : gap 1 (1+h+v)<0 := by
    rw [add_right_comm,gap_add _ _ _ (norm_one_iff_sq.mp (by simp [v,ze_unit]))]
    have key := mul_pos hcos (hO.1)
    have NC := mul_nonneg (sub_nonneg.mpr (Real.cos_le_one t)) (Complex.normSq_nonneg h)
    dsimp [v,dot]; simp only [zeta,omega,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero,ph_re,ph_im,sqrt_R]
    dsimp [m] at N; nlinarith [mul_nonneg (mul_nonneg hsin.le hx.le) (sub_nonneg.mpr Rbounds.1.le),mul_nonneg hsin.le (add_nonneg hx.le hy)]
  exact ((om_diamond.rotate (ph_norm t)).local_color (p := 1+h) ⟨hp (Or.inl hO), hv (by simpa using gv),hu (by simpa using gu),hw⟩ hc)

lemma outward_local {s : Pure} {b : Bool} (hs : Switch s 0 b) {c : ℂ → Fin 3} (hc : ProperThree s.mask c) :
    ∀ᶠ h in 𝓝 (0:ℂ), Out h → ∀ᶠ q in 𝓝 (1+h), c q=c (1+h) := by
  have Hc : ProperThree (mirror s).mask (fun z => c (conj z)) := fun _ hx _ hy h => hc ((mirror_mem ..).mp hx) ((mirror_mem ..).mp hy) (by simpa only [← map_sub,Complex.norm_conj] using h)
  have H := upper_local (mirror_switch hs) Hc
  have ht : Tendsto (conj : ℂ → ℂ) (𝓝 0) (𝓝 0) := by simpa using Complex.continuous_conj.tendsto 0
  filter_upwards [upper_local hs hc, ht.eventually H] with h hp hn hO
  by_cases hi : 0≤h.im
  · exact hp hO hi
  · have hh := hn ((out_conj _).mpr hO) (by simp; linarith)
    have ht' : Tendsto (conj : ℂ → ℂ) (𝓝 (1+h)) (𝓝 (1+conj h)) := by simpa using Complex.continuous_conj.tendsto (1+h)
    simpa using ht'.eventually hh

/-- Vertical segments from the curved sector to its radial spine stay in the sector. -/
lemma out_vert {h : ℂ} (hO : Out h) (hy : |h.im|<R/2) (hx : 0<h.re) {y : ℝ} (hle : |y|≤|h.im|) : Out ⟨h.re,y⟩ := by
  have h1 : 0< h.re*h.re+h.im*h.im+h.re-R*|h.im| := by
    rcases le_total 0 h.im with hh|hh
    · simpa [Complex.normSq_apply,abs_of_nonneg hh] using hO.1
    · simpa [Complex.normSq_apply,abs_of_nonpos hh] using hO.2
  have hm := mul_nonneg (sub_nonneg.mpr hle) (show 0≤R-|h.im|-|y| by linarith)
  have H : 0<h.re*h.re+y*y+h.re-R*|y| := by nlinarith [sq_abs y,sq_abs h.im]
  unfold Out; simp [Complex.normSq_apply]; constructor <;> nlinarith [mul_nonneg Rpos.le (sub_nonneg.mpr (le_abs_self y)),mul_nonneg Rpos.le (show 0≤|y|+y by linarith [neg_abs_le y]) ]

/-- Monochromatic radial spine and both curved flanks, uniformly sufficiently close to 1. -/
theorem outward_color {s : Pure} {b : Bool} (hs : Switch s 0 b) {c : ℂ → Fin 3} (hc : ProperThree s.mask c) :
    ∃ C : Fin 3, ∀ᶠ h in 𝓝 (0:ℂ), Out h → 0<h.re → c (1+h)=C := by
  obtain ⟨r,hr,H⟩ := Metric.mem_nhds_iff.mp (outward_local hs hc)
  let f (h : ℂ) := c (1+h)
  have cont (h : ℂ) (hn : ‖h‖<r) (ho : Out h) : ContinuousAt f h := by
    have H' := H (show h ∈ ball 0 r by simpa using hn) ho
    exact continuousAt_const.congr_of_eventuallyEq ((show Continuous (fun h : ℂ => 1+h) by fun_prop).continuousAt.tendsto.eventually H')
  have hray (x : ℝ) (hx : x ∈ Ioo 0 r) : ContinuousAt (fun y : ℝ => f y) x := by
    apply (cont _ (by simpa [abs_of_pos hx.1] using hx.2) (by simp [Out,Complex.normSq_apply]; nlinarith [hx.1,sq_nonneg x])).comp Complex.continuous_ofReal.continuousAt
  refine ⟨f (r/2),?_⟩
  filter_upwards [ball_mem_nhds (0:ℂ) hr,(Complex.continuous_im.abs.tendsto 0).eventually (gt_mem_nhds (show |(0:ℂ).im|<R/2 by simp [Rpos]))] with h hn hy ho hx
  have hn' : ‖h‖<r := by simpa using hn
  have hr' : h.re ∈ Ioo 0 r := ⟨hx,(Complex.re_le_norm h).trans_lt hn'⟩
  have hR := isPreconnected_Ioo.constant (fun y hy => (hray y hy).continuousWithinAt) hr' (show r/2 ∈ Ioo 0 r by constructor <;> linarith)
  let g (t : ℝ) := (⟨h.re,t*h.im⟩ : ℂ)
  have hg : Continuous g := by
    have H (t : ℝ) : g t = (h.re:ℂ) + ((t*h.im:ℝ):ℂ)*Complex.I := by apply Complex.ext <;> simp [g]
    rw [show g = _ from funext H]; fun_prop
  have hG (t : ℝ) (ht : t ∈ Icc 0 1) : ContinuousAt (fun t => f (g t)) t := by
    have Ht : |t*h.im| ≤ |h.im| := by rw [abs_mul,abs_of_nonneg ht.1]; simpa using mul_le_mul_of_nonneg_right ht.2 (abs_nonneg h.im)
    have hsn : ‖g t‖≤‖h‖ := by have Hs := sq_le_sq.mpr Ht; rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),Complex.sq_norm,Complex.sq_norm]; simp [g,Complex.normSq_apply]; nlinarith
    exact (cont _ (hsn.trans_lt hn') (out_vert ho hy hx Ht)).comp hg.continuousAt
  have H' := isPreconnected_Icc.constant (fun t ht => (hG t ht).continuousWithinAt) (right_mem_Icc.mpr (zero_le_one' ℝ)) (left_mem_Icc.mpr zero_le_one)
  rw [show g 1=h by simp [g],show g 0=(h.re:ℂ) by apply Complex.ext <;> simp [g]] at H'
  simpa using H'.trans hR

end
end HNSel.Sharp
