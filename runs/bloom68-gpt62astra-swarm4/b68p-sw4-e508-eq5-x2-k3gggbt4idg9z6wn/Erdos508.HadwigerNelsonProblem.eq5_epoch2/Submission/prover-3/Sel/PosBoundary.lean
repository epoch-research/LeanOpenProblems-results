import Submission.Sel.PosBoundaryPose

/-! Positive essential boundary precludes a proper three-coloring, even after a
planar null deletion. The proof yields positive measure of successful spindle poses.
No measurability of the coloring or of the deletion set is required. -/
namespace HNSel.PosBoundary
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal

/-- Each single posed site has absolutely continuous planar law. -/
lemma posed_ac (p : ℂ) : Measure.QuasiMeasurePreserving
    (fun z : ℂ × ℝ => phase z.2 * (z.1 + p)) (volume.prod volume) volume := by
  apply QuasiMeasurePreserving.prod_of_left (by unfold phase; fun_prop)
  refine .of_forall fun t => ⟨by dsimp; fun_prop,Measure.AbsolutelyContinuous.mk fun Z hm hZ => ?_⟩
  rw [Measure.map_apply (show Measurable (fun x : ℂ => phase t * (x+p)) by fun_prop) hm]
  refine measure_mono_null (t := (fun w : ℂ => w / phase t - p) '' Z) ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((show Differentiable ℝ (fun w : ℂ => w/phase t - p) by fun_prop).differentiableOn) hZ)
  intro b hb
  exact ⟨_,hb,by simp [mul_div_cancel_left₀ _ (phase_ne t)]⟩

lemma pose_isometry (b : ℂ) (t : ℝ) : Isometry (fun z : ℂ => phase t * (b+z)) := by
  apply Isometry.of_dist_eq; intro x y
  rw [dist_eq_norm,dist_eq_norm,← mul_sub,add_sub_add_left_eq_sub,norm_mul,norm_phase,one_mul]

/-- Positive (product Lebesgue) measure of true direct poses in the mask, even
after an arbitrary planar null deletion. The angular lifts are the actual chosen
representatives, not a.e.-modified sign classes. -/
theorem exists_measurable_spindle_poses {A : Set ℝ} (hA : MeasurableSet A) (hf : flip A)
    (hF : volume (frontierSet A) ≠ 0) {N : Set ℂ} (hN : volume N = 0) :
    ∃ W : Set (ℂ × ℝ), MeasurableSet W ∧ 0 < (volume.prod volume) W ∧
      ∀ z ∈ W, ∀ i, phase z.2 * (z.1 + site i) ∈ atomMask A Aᶜ \ N := by
  classical
  obtain ⟨s,O,hO,h₀,hv⟩ := nominal_open hA hf hF partnerAngle
  obtain ⟨D,ψ,hD,hDn,hDfin,hψ,hpatch⟩ := saturated_patch O hO h₀
  let μ : Measure ℂ := volume.restrict D
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDfin
  have : NeZero μ := ⟨mt Measure.restrict_eq_zero.mp (hD.measure_ne_zero volume hDn)⟩
  have hbase : ∀ᵐ b ∂μ, b ∈ D := ae_restrict_mem hD.measurableSet
  have hres (k : MarkIx) (b : ℂ) (hb : b ∈ D) : ‖b + site k.1 - phase (ψ k b)‖ = 1 := by
    obtain ⟨i,k⟩ := k
    have H := (hpatch _ hb).2 i
    rw [← H.1]; cases k <;> simp [norm_phase]
  have hd (i j : MarkIx) (hne : j ≠ i) : μ.map (fun b => ψ j b - ψ i b) ≪ volume := by
    apply difference_ac_on D (site i.1) (site j.1) (ψ i) (ψ j) (hψ i) (hψ j) (hres i) (hres j)
    intro b hb
    rcases i with ⟨i,e⟩; rcases j with ⟨j,k⟩
    by_cases hij : i = j
    · subst j; right; have H := ((hpatch _ hb).2 i).2
      cases e <;> cases k <;> first | exact (hne rfl).elim | exact H | exact H.symm
    · exact Or.inl fun h => hij (site_inj h)
  have hsup : (μ.prod volume) (angularEvent ψ (fun k => esupp (prescribed A s k))) ≠ 0 := by
    intro H
    obtain ⟨b,hb,hz⟩ := (hbase.and (Measure.measure_ae_null_of_prod_null H)).exists
    exact hv _ (hpatch _ hb).1 hz
  have hact := support_transfer ψ hψ hd _ (measurable_prescribed hA s) hsup
  have hBD : ∀ᵐ z : ℂ × ℝ ∂μ.prod volume, z.1 ∈ D := Measure.quasiMeasurePreserving_fst.ae hbase
  have hμ : μ.prod (volume : Measure ℝ) ≤ volume.prod volume := Measure.prod_mono Measure.restrict_le_self le_rfl
  have hN' : ∀ᵐ z : ℂ × ℝ ∂μ.prod volume, ∀ i, phase z.2 * (z.1 + site i) ∉ N := by
    apply eventually_all.mpr; intro i
    have hnull : ∀ᵐ x : ℂ, x ∉ N := by simpa [ae_iff] using hN
    exact ((posed_ac (site i)).mono_left hμ.absolutelyContinuous).ae hnull
  obtain ⟨Z,hZ,hZm,hZ₀⟩ := exists_measurable_superset_of_null (ae_iff.mp (hBD.and hN'))
  let W := angularEvent ψ (prescribed A s) \ Z
  refine ⟨W,(measurable_angularEvent hψ (measurable_prescribed hA s)).diff hZm,?_,?_⟩
  · apply hμ.absolutelyContinuous.pos_mono
    simpa [W,measure_sdiff_null hZ₀] using pos_iff_ne_zero.mpr hact
  rintro ⟨b,t⟩ ⟨ht,hnot⟩ i
  have ⟨hb,hn⟩ := not_not.mp (mt (@hZ (b,t)) hnot)
  refine ⟨?_,hn i⟩
  let a := t + ψ (i,true) b
  let d := t + ψ (i,false) b
  have ha := ht (i,true)
  have hd' := ht (i,false)
  have hsum : phase a + phase d = phase t * (b + site i) := by
    dsimp only [a,d]
    rw [phase_add,phase_add,← mul_add,((hpatch _ hb).2 i).1]
  cases he : s i
  · exact ⟨d,by simpa [d,prescribed,he] using hd',a,by simpa [a,prescribed,he] using ha,add_comm (phase d) _ ▸ hsum⟩
  · exact ⟨a,by simpa [a,prescribed,he] using ha,d,by simpa [d,prescribed,he] using hd',hsum⟩

/-- Frequently-in-pose-measure formulation, obtained from the Borel witness. -/
theorem spindle_poses {A : Set ℝ} (hA : MeasurableSet A) (hf : flip A)
    (hF : volume (frontierSet A) ≠ 0) {N : Set ℂ} (hN : volume N = 0) :
    ∃ᵐ z : ℂ × ℝ ∂volume.prod volume, ∀ i, phase z.2 * (z.1 + site i) ∈ atomMask A Aᶜ \ N := by
  obtain ⟨W,_,hw,hs⟩ := exists_measurable_spindle_poses hA hf hF hN
  exact frequently_ae_iff.mpr (fun hz => hw.ne' (measure_mono_null hs hz))

end HNSel.PosBoundary

namespace HNSel
open MeasureTheory Set
open PosBoundary

/-- The positive-essential-boundary branch of the angular selector obstruction. -/
theorem no_three_positive_boundary (A : Set ℝ) (hA : MeasurableSet A) (hflip : flip A)
    (hF : volume (esupp A ∩ esupp Aᶜ) ≠ 0) {N : Set ℂ} (hN : volume N = 0) (c : ℂ → Fin 3) :
    ¬ ProperThree (atomMask A Aᶜ \ N) c := by
  obtain ⟨⟨b,t⟩,h⟩ := (spindle_poses hA hflip hF hN).exists
  exact no_three_site_image _ (pose_isometry b t) h c

end HNSel
