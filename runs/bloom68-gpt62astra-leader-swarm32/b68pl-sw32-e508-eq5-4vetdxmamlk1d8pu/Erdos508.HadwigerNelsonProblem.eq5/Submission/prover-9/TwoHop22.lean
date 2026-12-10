import Mathlib

/-! # Passing a two-unit-step angular almost-everywhere constraint to area measure -/
namespace HN
open Set Filter Complex MeasureTheory
noncomputable section

/-- Two ordered unit steps from a fixed base point. -/
def twoHop (p : ℂ) (t : ℝ × ℝ) : ℂ := p + circleMap 0 1 t.1 + circleMap 0 1 t.2

theorem volume_image_twoHop_null (p : ℂ) {S : Set (ℝ × ℝ)} (hS : volume S = 0) :
    volume (twoHop p '' S) = 0 := by
  let F : ℂ → ℂ := fun z => twoHop p (z.re,z.im)
  have hF : Differentiable ℝ F := by dsimp [F,twoHop,circleMap]; fun_prop
  have H := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (f:=F) volume
    (s:=measurableEquivRealProd ⁻¹' S) hF.differentiableOn
    (by rwa [volume_preserving_equiv_real_prod.measure_preimage_emb measurableEquivRealProd.measurableEmbedding])
  refine measure_mono_null ?_ H
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨measurableEquivRealProd.symm t, by simpa using ht, by simp [F]⟩

private theorem foldAngle (a t : ℝ) : ∃ x ∈ Ico a (a+2*Real.pi), circleMap 0 1 x = circleMap 0 1 t :=
  ⟨toIcoMod Real.two_pi_pos a t,toIcoMod_mem_Ico _ _ _,
    (periodic_circleMap _ _).sub_zsmul_eq (toIcoDiv Real.two_pi_pos a t)⟩

/-- The two-step sum covers the closed disk, even using any full half-open period. -/
theorem coveredBy_twoHop (a : ℝ) (p : ℂ) :
    Metric.closedBall p 2 ⊆ twoHop p '' ((Ico a (a+2*Real.pi)) ×ˢ (Ico a (a+2*Real.pi))) := by
  intro z hz
  let w := z-p
  let δ := Real.arccos (‖w‖/2)
  have hw : ‖w‖ ≤ 2 := by simpa [w, Metric.mem_closedBall, dist_eq_norm] using hz
  have hδ : 2*Real.cos δ = ‖w‖ := by
    rw [show Real.cos δ = ‖w‖ / 2 from Real.cos_arccos (by linarith [norm_nonneg w]) (by linarith)]; ring
  obtain ⟨x,hx,hxe⟩ := foldAngle a (w.arg + δ)
  obtain ⟨y,hy,hye⟩ := foldAngle a (w.arg + -δ)
  refine ⟨(x,y), ⟨hx,hy⟩, ?_⟩
  have he (s t : ℝ) : circleMap 0 1 (s+t) = circleMap 0 1 s * circleMap 0 1 t := by rw [circleMap_zero_mul,one_mul]
  have hcos : circleMap 0 1 δ + circleMap 0 1 (-δ) = (‖w‖ : ℂ) := by
    apply Complex.ext
    · simpa [circleMap_zero_re, two_mul] using hδ
    · simp [circleMap_zero_im]
  simp only [twoHop, hxe, hye, he]
  rw [add_assoc, ← mul_add, hcos, mul_comm (circleMap _ _ _)]
  simp [circleMap, norm_mul_exp_arg_mul_I,w]

/-- A Borel property valid after two random angular steps holds area-a.e. in the disk. -/
theorem ae_ball_of_twoHop (a : ℝ) (p : ℂ) {B : Set ℂ} (hB : MeasurableSet B)
    (h : ∀ᵐ x ∂volume.restrict (Ico a (a+2*Real.pi)),
          ∀ᵐ y ∂volume.restrict (Ico a (a+2*Real.pi)), twoHop p (x,y) ∈ B) :
    ∀ᵐ z ∂volume.restrict (Metric.closedBall p 2), z ∈ B := by
  let J := Ico a (a+2*Real.pi)
  have hf : Measurable (twoHop p) := by unfold twoHop circleMap; fun_prop
  have h' : ∀ᵐ t ∂(volume.restrict J).prod (volume.restrict J), twoHop p t ∈ B :=
    (Measure.ae_prod_iff_ae_ae (hf hB)).2 h
  let S := ((twoHop p ⁻¹' B)ᶜ ∩ (J ×ˢ J))
  have hS : volume S = 0 := by
    rw [ae_iff, Measure.prod_restrict, Measure.restrict_apply' (measurableSet_Ico.prod measurableSet_Ico)] at h'
    exact h'
  rw [ae_iff, Measure.restrict_apply' Metric.isClosed_closedBall.measurableSet]
  refine measure_mono_null ?_ (volume_image_twoHop_null p hS)
  rintro z ⟨hzB,hzd⟩
  obtain ⟨t,ht,rfl⟩ := coveredBy_twoHop a p hzd
  exact ⟨t,⟨hzB,ht⟩,rfl⟩

/-- A version without *any* measurability assumption on `B`: the inner step must then
work everywhere on the unit circle (on the first-step conull set). -/
theorem ae_ball_of_twoHop_all (a : ℝ) (p : ℂ) {B : Set ℂ}
    (h : ∀ᵐ x ∂volume.restrict (Ico a (a+2*Real.pi)), ∀ y : ℝ, twoHop p (x,y) ∈ B) :
    ∀ᵐ z ∂volume.restrict (Metric.closedBall p 2), z ∈ B := by
  let J := Ico a (a+2*Real.pi)
  let Bad := {x | ¬∀y, twoHop p (x,y) ∈ B} ∩ J
  have hBad : volume Bad = 0 := by rwa [ae_iff, Measure.restrict_apply' measurableSet_Ico] at h
  have hS : volume (Bad ×ˢ J) = 0 := by rw [Measure.volume_eq_prod,Measure.prod_prod,hBad,zero_mul]
  rw [ae_iff, Measure.restrict_apply' Metric.isClosed_closedBall.measurableSet]
  refine measure_mono_null ?_ (volume_image_twoHop_null p hS)
  rintro z ⟨hzB,hzd⟩
  obtain ⟨t,ht,rfl⟩ := coveredBy_twoHop a p hzd
  exact ⟨t, ⟨⟨fun hh => hzB (hh t.2),ht.1⟩,ht.2⟩,rfl⟩
end
end HN
