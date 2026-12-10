import Submission.Sel.DilationBands

/-! Turn derivative data and the original two-test moving rule into a uniform
cone of forward transport. Analyticity of the expansion is unnecessary. -/
namespace HNSel.Dilation
open Set Filter Metric
open scoped Topology
noncomputable section

/-- The rule is required at every frontier center in the patch, with a
*single* bound on the offset, as in (3). -/
def LocalRuleAt (A B F : Set ℝ) (J G : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∀ y u : ℝ, |y| < δ → |u-y| < δ → y ∈ F → u ∈ A →
    y + J (u-y) ∈ B → y + G (u-y) ∈ A

/-- The special case in which the moving centers are the frontier of `A`. -/
abbrev LocalRule (A B : Set ℝ) := LocalRuleAt A B (frontier A)

/-- Near zero one may transport at any specified center `y ∈ F` in a narrow
positive cone `0 ≤ y ≤ c*u`. -/
def ConeRule (A F : Set ℝ) (G : ℝ → ℝ) (R c : ℝ) : Prop :=
  ∀ ⦃y u : ℝ⦄, 0 ≤ y → 0 < u → u ≤ R → y ≤ c*u → y ∈ F → u ∈ A → y+G (u-y) ∈ A

private lemma closed_radius {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝 (0:ℝ), P x) :
    ∃ R > 0, ∀ x ∈ Icc 0 R, P x := by
  obtain ⟨r,hr,H⟩ := Metric.eventually_nhds_iff_ball.mp h
  exact ⟨r/2,half_pos hr,fun x hx => H x (by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hx.1]; linarith [hx.2])⟩

/-- Strict differentiability controls *two-point* slopes, even on intervals
much shorter than their distances from zero. Ordinary differentiability alone
does not give this estimate. -/
lemma secants_of_strict {G : ℝ → ℝ} {d l K : ℝ} (hg : HasStrictDerivAt G d 0)
    (hl : l < d) (hK : d < K) : ∃ R > 0, ContinuousOn G (Icc 0 R) ∧ Secants G R l K := by
  let e := min (d-l) (K-d)
  have he : 0 < e := lt_min (sub_pos.mpr hl) (sub_pos.mpr hK)
  have H : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0),
      ‖G z.1 - G z.2 - (z.1-z.2)*d‖ ≤ e*‖z.1-z.2‖ :=
    (hasDerivAtFilter_iff_isLittleO.mp hg).bound he
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff_ball.mp H
  obtain ⟨C,W,hW,hC⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨s,hs,hs'⟩ := closed_radius hW
  let R := min (r/2) s
  have hball (x : ℝ) (hx : x ∈ Icc 0 R) : x ∈ ball (0:ℝ) r := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hx.1]; linarith [hx.2,min_le_left (r/2) s]
  refine ⟨R,lt_min (half_pos hr) hs,hC.continuousOn.mono (fun x hx => hs' x ⟨hx.1,hx.2.trans (min_le_right ..)⟩),?_⟩
  intro u v hu huv hv
  have H' := hr' (v,u) (by rw [← ball_prod_same]; exact ⟨hball v ⟨hu.trans huv,hv⟩,hball u ⟨hu,huv.trans hv⟩⟩)
  simp only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr huv)] at H'
  obtain ⟨h₁,h₂⟩ := abs_le.mp H'
  constructor
  · nlinarith only [h₁,mul_le_mul_of_nonneg_right (min_le_left (d-l) (K-d)) (sub_nonneg.mpr huv)]
  · nlinarith only [h₂,mul_le_mul_of_nonneg_right (min_le_right (d-l) (K-d)) (sub_nonneg.mpr huv)]

/-- The derivative of `J` only needs to be the ordinary derivative at zero.
Make `y` small relative to `u` so that `y+J(u-y)` lands strictly to the left. -/
lemma cone_of_rule {A B F : Set ℝ} {J G : ℝ → ℝ} {j δ : ℝ}
    (hδ : 0 < δ) (hleft : Ioo (-δ) 0 ⊆ B) (hj₀ : J 0 = 0)
    (hj : HasDerivAt J j 0) (hj' : j < 0) (rule : LocalRuleAt A B F J G δ) :
    ∃ R > 0, ∃ c > 0, c ≤ 1 ∧ ConeRule A F G R c := by
  let k := -j/2
  have hk : 0 < k := by dsimp [k]; linarith
  have hjb : ∀ᶠ z in 𝓝 (0:ℝ), ‖J z - J 0 - (z-0)*j‖ ≤ k*‖z-0‖ := hj.isLittleO.bound hk
  have hjc : ∀ᶠ z in 𝓝 (0:ℝ), -δ < J z := hj.continuousAt (lt_mem_nhds (by simpa only [hj₀] using neg_neg_of_pos hδ))
  obtain ⟨s,hs,H⟩ := closed_radius (hjb.and hjc)
  let R := min s (δ/2)
  let c := min (1/2) (k/4)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hc' : c ≤ 1/2 := min_le_left ..
  have hRs : R ≤ s := min_le_left ..
  have hRδ : R < δ := (min_le_right ..).trans_lt (half_lt_self hδ)
  refine ⟨R,lt_min hs (half_pos hδ),c,hc,by linarith,?_⟩
  intro y u hy hu huR hyu hm' hau
  have hyhalf : y ≤ (1/2)*u := hyu.trans (mul_le_mul_of_nonneg_right hc' hu.le)
  have hyk : y ≤ (k/4)*u := hyu.trans (mul_le_mul_of_nonneg_right (min_le_right ..) hu.le)
  have hdiff : 0 ≤ u-y := by linarith
  obtain ⟨habs,hlo⟩ := H (u-y) ⟨hdiff,by linarith⟩
  simp only [hj₀,sub_zero,Real.norm_eq_abs,abs_of_nonneg hdiff] at habs
  have hh := (abs_le.mp habs).2
  have hk' : j = -2*k := by dsimp [k]; ring
  rw [hk'] at hh
  apply rule y u (by rw [abs_of_nonneg hy]; linarith) (by rw [abs_of_nonneg hdiff]; linarith) hm' hau
  apply hleft; constructor
  · linarith
  · nlinarith only [hh,hyk,mul_le_mul_of_nonneg_left hyhalf hk.le,mul_pos hk hu]

/-- After narrowing the cone, continuous transport extends from actual points
to their closure, with the *same set of allowed centers*. No continuity of `J`
away from zero is used. -/
lemma ConeRule.on_closure {A F : Set ℝ} {G : ℝ → ℝ} {R T c : ℝ}
    (move : ConeRule A F G R c) (hR : 0 < R) (hT : 0 < T) (hc : 0 < c) (hc' : c ≤ 1)
    (hG : ContinuousOn G (Icc 0 T)) : ConeRule (closure A) F G (min R T / 2) (c/2) := by
  intro y u hy hu huR hyu hyF huA
  have hsmall := half_lt_self (lt_min hR hT)
  have huR' : u < R := (huR.trans_lt hsmall).trans_le (min_le_left ..)
  have huT : u < T := (huR.trans_lt hsmall).trans_le (min_le_right ..)
  have hyc : y < c*u := by nlinarith only [hyu,mul_pos hc hu]
  have hdy : 0 < u-y := by nlinarith only [hyc,mul_le_mul_of_nonneg_right hc' hu.le]
  have hgc := hG.continuousAt (Icc_mem_nhds hdy (by linarith : u-y < T))
  have hsub : ContinuousAt (fun v : ℝ => v-y) u := by fun_prop
  have hct : ContinuousAt (fun v : ℝ => y+G (v-y)) u :=
    continuousAt_const.add (hgc.comp (f := fun v : ℝ => v-y) hsub)
  apply mem_closure_of_frequently_of_tendsto (f := fun v => y+G (v-y)) _ hct.tendsto
  apply (mem_closure_iff_frequently.mp huA).mp
  have he : ∀ᶠ v in 𝓝 u, y < c*v := (show Continuous (fun v : ℝ => c*v) by fun_prop).continuousAt (lt_mem_nhds hyc)
  filter_upwards [he,lt_mem_nhds hu,gt_mem_nhds huR'] with v hycv hv hvR hvA
  exact move hy hv hvR.le hycv.le hyF hvA

lemma patch_of_cone {A : Set ℝ} {G : ℝ → ℝ} {r c d : ℝ}
    (hm : 0 ∈ frontier A) (hr : 0 < r) (hc : 0 < c) (hc' : c ≤ 1)
    (move : ConeRule A (frontier A) G r c) (hg₀ : G 0 = 0) (hg : HasStrictDerivAt G d 0) (hd : 1 < d) :
    ∃ R l K, Patch A G R l K c := by
  let l := (1+d)/2
  let K := d+1
  have hl : 1 < l := by dsimp [l]; linarith
  have hld : l < d := by dsimp [l]; linarith
  have hK : d < K := lt_add_one d
  obtain ⟨T,hT,hcont,hsec⟩ := secants_of_strict hg hld hK
  exact ⟨min r T,l,K,⟨lt_min hr hT,hl,hld.le.trans hK.le,hc,hc',hg₀,hm,
    hcont.mono (Icc_subset_Icc_right (min_le_right ..)),fun _ _ h₁ h₂ h₃ => hsec h₁ h₂ (h₃.trans (min_le_right ..)),
    fun _ _ hy hu huR => move hy hu (huR.trans (min_le_left ..))⟩⟩

lemma patch_of_rule {A B : Set ℝ} {J G : ℝ → ℝ} {j d δ : ℝ}
    (hδ : 0 < δ) (hm : 0 ∈ frontier A) (hleft : Ioo (-δ) 0 ⊆ B)
    (hj₀ : J 0 = 0) (hg₀ : G 0 = 0) (hj : HasDerivAt J j 0) (hj' : j < 0)
    (hg : HasStrictDerivAt G d 0) (hd : 1 < d) (rule : LocalRule A B J G δ) :
    ∃ R l K c, Patch A G R l K c := by
  obtain ⟨r,hr,c,hc,hc',hmv⟩ := cone_of_rule hδ hleft hj₀ hj hj' rule
  obtain ⟨R,l,K,P⟩ := patch_of_cone hm hr hc hc' hmv hg₀ hg hd
  exact ⟨R,l,K,c,P⟩

end
end HNSel.Dilation
