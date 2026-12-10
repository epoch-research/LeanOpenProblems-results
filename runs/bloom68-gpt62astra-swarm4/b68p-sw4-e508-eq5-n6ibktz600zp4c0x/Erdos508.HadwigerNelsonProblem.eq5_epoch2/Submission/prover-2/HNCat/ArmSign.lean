import Submission.HNCat.ArmPair

/-! # Angular sign test for two closed-support arms through the same center -/

namespace HNCat
open Set Filter Topology
open scoped RealInnerProductSpace

variable {M : OpenModel} {o : ℂ} {c : Digit}

private theorem arm_in_component {d : ℂ} (h : Arm M o c d) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, o + (r:ℂ)*d ∈ connectedComponentIn (supp M c) o := by
  let f (r : ℝ) := o+(r:ℂ)*d
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hf : Tendsto f (𝓝[>] 0) (𝓝 o) := by
    simpa [f] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have ho : o ∈ supp M c := (isClosed_supp M c).mem_of_tendsto hf h
  obtain ⟨k, hk, hall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  have hset : f '' Ico 0 k ⊆ supp M c := by
    rintro _ ⟨r,⟨hr,hk'⟩,rfl⟩
    rcases hr.eq_or_lt with rfl | hr
    · simpa [f] using ho
    · exact hall ⟨hr,hk'⟩
  have hor : o ∈ f '' Ico 0 k := ⟨0, ⟨le_rfl,hk⟩, by simp [f]⟩
  have hsub := (isPreconnected_Ico.image f hc.continuousOn).subset_connectedComponentIn hor hset
  filter_upwards [Ioo_mem_nhdsGT hk] with r hr using hsub (mem_image_of_mem f ⟨hr.1.le,hr.2⟩)

private theorem radial_dist_sq {d u : ℂ} (hu : ‖u‖ = 1) (hd : ‖d‖ = 1) (r : ℝ) :
    dist (o+(r:ℂ)*d) (o+u) ^ 2 = 1 + r^2 - 2*r*⟪d,u⟫ := by
  rw [dist_add_left, dist_eq_norm, ← Complex.real_smul, norm_sub_sq_real, norm_smul,
    hd, hu, real_inner_smul_left, Real.norm_eq_abs]; ring_nf; rw [sq_abs]; ring

private theorem arm_straddle {d d' u : ℂ} (hu : ‖u‖ = 1) (hd : ‖d‖ = 1) (hd' : ‖d'‖ = 1)
    (ha : Arm M o c d) (hb : Arm M o c d') (hs : o+u ∈ supp M c) :
    ¬ (0 < ⟪d,u⟫ ∧ ⟪d',u⟫ < 0) := by
  rintro ⟨hpos,hneg⟩
  obtain ⟨r,hr,hr0,hrp⟩ := ((arm_in_component ha).and (Ioo_mem_nhdsGT hpos)).exists
  obtain ⟨s,hs',hs0⟩ := ((arm_in_component hb).and (self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0))).exists
  have hrs := radial_dist_sq (o := o) hu hd r; have hss := radial_dist_sq (o := o) hu hd' s
  have hrlt : dist (o+(r:ℂ)*d) (o+u) < 1 := by
    nlinarith [dist_nonneg (x := o+(r:ℂ)*d) (y := o+u), mul_pos hr0 (sub_pos.mpr hrp), mul_pos hr0 hpos]
  have hsgt : 1 < dist (o+(s:ℂ)*d') (o+u) := by
    have hs0' : 0 < s := hs0
    nlinarith [dist_nonneg (x := o+(s:ℂ)*d') (y := o+u), sq_nonneg s, mul_neg_of_pos_of_neg hs0' hneg]
  exact strict_crossing isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hr hs' hrlt hsgt hs

/-- For two unit arms in a support, every rim point in that support has weakly
compatible dot signs against both arms. -/
theorem Arm.inner_product_nonneg {d d' u : ℂ} (ha : Arm M o c d) (hb : Arm M o c d')
    (hu : ‖u‖ = 1) (hd : ‖d‖ = 1) (hd' : ‖d'‖ = 1) (hs : o+u ∈ supp M c) :
    0 ≤ ⟪d,u⟫ * ⟪d',u⟫ := by
  by_contra! hh
  rcases mul_neg_iff.mp hh with h | h
  · exact arm_straddle hu hd hd' ha hb hs h
  · exact arm_straddle hu hd' hd hb ha hs ⟨h.2,h.1⟩

private theorem sin_tangent (a v : ℝ) :
    ⟪Complex.I*circleMap 0 1 v, circleMap 0 1 a⟫ = Real.sin (a-v) := by
  rw [Complex.inner, Real.sin_sub]
  simp [Complex.mul_re, Complex.mul_im, circleMap_zero_re, circleMap_zero_im]

/-- Along one angle-regular support arc some angle has nonzero sine from the specified line. -/
private theorem exists_transverse_angle (a v : ℝ)
    (h : ∀ᶠ t in 𝓝 a, c ∈ allowed M (circleMap o 1 t)) :
    ∃ t, c ∈ allowed M (circleMap o 1 t) ∧ Real.sin (t-v) ≠ 0 := by
  have hh := (countable_range (fun n : ℤ => (n : ℝ)*Real.pi+v)).dense_compl ℝ
  obtain ⟨t, ht, hc⟩ := ((mem_closure_iff_frequently.mp (hh a)).and_eventually h).exists
  refine ⟨t,hc,?_⟩
  rintro hs
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
  exact ht ⟨n, by linarith⟩

/-- Opposite tangents cannot both have `c` if `c` occurs throughout a regular arc. -/
theorem not_opposite_arms {v a : ℝ} (h : ∀ᶠ t in 𝓝 a, c ∈ allowed M (circleMap o 1 t))
    (hpos : Arm M o c (Complex.I*circleMap 0 1 v)) (hneg : Arm M o c (-(Complex.I*circleMap 0 1 v))) : False := by
  obtain ⟨t,ht,hn⟩ := exists_transverse_angle a v h
  have hs : o + circleMap 0 1 t ∈ supp M c := by simpa [circleMap, allowed, supp] using ht
  have hb := hpos.inner_product_nonneg hneg (by simp : ‖circleMap 0 1 t‖ = 1) (by simp) (by simp) hs
  rw [inner_neg_left, sin_tangent] at hb
  nlinarith [sq_pos_of_ne_zero hn]

/-- Explicit normalized product identity for arms obtained by choosing an orientation. -/
theorem arm_signs {a v w s t : ℝ}
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hv : Arm M o c ((s:ℂ)*(Complex.I*circleMap 0 1 v)))
    (hw : Arm M o c ((t:ℂ)*(Complex.I*circleMap 0 1 w)))
    (ha : c ∈ allowed M (circleMap o 1 a)) :
    0 ≤ (s * Real.sin (a-v)) * (t * Real.sin (a-w)) := by
  have h' : o + circleMap 0 1 a ∈ supp M c := by simpa [circleMap, allowed, supp] using ha
  have hb := hv.inner_product_nonneg hw (by simp : ‖circleMap 0 1 a‖ = 1)
    (by rcases hs with rfl|rfl <;> simp) (by rcases ht with rfl|rfl <;> simp) h'
  simpa only [← Complex.real_smul, real_inner_smul_left, sin_tangent] using hb

end HNCat
