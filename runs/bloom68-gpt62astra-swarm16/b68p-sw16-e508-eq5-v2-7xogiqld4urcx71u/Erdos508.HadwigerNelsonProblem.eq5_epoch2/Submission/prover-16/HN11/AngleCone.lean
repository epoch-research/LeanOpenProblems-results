import Submission.HN11.SliceBase

/-! # From bad angles to a bad cone -/

namespace HN11

open Set MeasureTheory Complex
open scoped ENNReal

private def angleSector (F : Set ℝ) : Set ℂ := {z | z ≠ 0 ∧ z.arg ∈ F}

private theorem measurableSet_angleSector {F : Set ℝ} (hF : MeasurableSet F) :
    MeasurableSet (angleSector F) :=
  (measurableSet_singleton (0 : ℂ)).compl.inter (Complex.measurable_arg hF)

/-- On the polar rectangle `(1,2) × F`, the area Jacobian is at least one. -/
private theorem volume_angleSector_ne_zero {F : Set ℝ} (hF : MeasurableSet F)
    (hsub : F ⊆ Ioo (-Real.pi) Real.pi) (hvol : volume F ≠ 0) :
    volume (angleSector F) ≠ 0 := by
  classical
  let R := Ioo (1 : ℝ) 2 ×ˢ F
  have hR : R ⊆ _root_.polarCoord.target := fun _ hp => ⟨zero_lt_one.trans hp.1.1, hsub hp.2⟩
  have hRvol : volume R = volume F := by
    dsimp only [R]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    norm_num
  let f := (angleSector F).indicator (1 : ℂ → ℝ≥0∞)
  let J := fun p : ℝ × ℝ => ENNReal.ofReal p.1 • f (Complex.polarCoord.symm p)
  have hJ (p : ℝ × ℝ) (hp : p ∈ R) : 1 ≤ J p := by
    have h : Complex.polarCoord (Complex.polarCoord.symm p) ∈ Ioi (0 : ℝ) ×ˢ F := by
      rw [Complex.polarCoord.right_inv (hR hp)]
      exact ⟨zero_lt_one.trans hp.1.1, hp.2⟩
    have hz : Complex.polarCoord.symm p ∈ angleSector F := by
      simpa only [Complex.polarCoord_apply, prodMk_mem_set_prod_eq, mem_Ioi, norm_pos_iff,
        angleSector, mem_ofPred_eq] using h
    simpa only [J, f, indicator_of_mem hz, Pi.one_apply, smul_eq_mul, mul_one] using
      ENNReal.one_le_ofReal.mpr hp.1.1.le
  have hle : volume R ≤ volume (angleSector F) := calc
    volume R = ∫⁻ _ in R, 1 := (setLIntegral_one _).symm
    _ ≤ ∫⁻ p in R, J p := setLIntegral_mono' (measurableSet_Ioo.prod hF) hJ
    _ ≤ ∫⁻ p in _root_.polarCoord.target, J p := lintegral_mono_set hR
    _ = ∫⁻ z, f z := Complex.lintegral_comp_polarCoord_symm f
    _ = volume (angleSector F) := lintegral_indicator_one (measurableSet_angleSector hF)
  exact (hvol.bot_lt.trans_le (hRvol ▸ hle)).ne'

private theorem measurePreserving_div_I : MeasurePreserving (fun z : ℂ => z / I) := by
  let u : Circle := ⟨I⁻¹, by simp [Submonoid.unitSphere]⟩
  have he : (fun z : ℂ => z / I) = rotation u := by
    funext z
    change z / I = I⁻¹ * z
    rw [div_eq_mul_inv, mul_comm]
  rw [he]
  exact (rotation u).measurePreserving

/-- A positive-measure family of angles with no nonzero core differences parallel to
`cis θ * I` yields an unoriented bad cone. -/
theorem badCone_of_angles {E : Set ℝ} (he : MeasurableSet E)
    (hbad : volume (E ∩ Ioo (-Real.pi) Real.pi) ≠ 0) {A B : Set ℂ}
    (havoid : ∀ θ ∈ E ∩ Ioo (-Real.pi) Real.pi, ∀ a ∈ core A, ∀ b ∈ core B,
      ∀ t : ℝ, t ≠ 0 → b - a ≠ t • (cis θ * Complex.I)) : BadCone A B := by
  let F := E ∩ Ioo (-Real.pi) Real.pi
  have hF : MeasurableSet F := he.inter measurableSet_Ioo
  let S := (fun z : ℂ => z / I) ⁻¹' angleSector F
  have hm := measurableSet_angleSector hF
  have hS : MeasurableSet S := hm.preimage measurePreserving_div_I.measurable
  have hvolS : volume S ≠ 0 :=
    (measurePreserving_div_I.measure_preimage hm.nullMeasurableSet).trans_ne
      (volume_angleSector_ne_zero hF inter_subset_right hbad)
  have hscale (r : ℝ) (hr : 0 < r) (z : ℂ) : r • z ∈ S ↔ z ∈ S := by
    change (r • z / I ≠ 0 ∧ arg (r • z / I) ∈ F) ↔ z / I ≠ 0 ∧ arg (z / I) ∈ F
    rw [smul_div_assoc, Complex.real_smul, Complex.arg_real_mul _ hr]
    simp [hr.ne']
  let T := S ∪ Neg.neg ⁻¹' S
  have hpos (r : ℝ) (hr : 0 < r) (z : ℂ) : r • z ∈ T ↔ z ∈ T := by
    change (r • z ∈ S ∨ -(r • z) ∈ S) ↔ z ∈ S ∨ -z ∈ S
    rw [← smul_neg, hscale _ hr, hscale _ hr]
  have hneg (z : ℂ) : -z ∈ T ↔ z ∈ T := by
    change (-z ∈ S ∨ - -z ∈ S) ↔ z ∈ S ∨ -z ∈ S
    rw [neg_neg, or_comm]
  have repr (z : ℂ) (hz : z ∈ S) : ∃ θ ∈ F, ∃ t : ℝ, t ≠ 0 ∧ z = t • (cis θ * I) := by
    change z / I ≠ 0 ∧ (z / I).arg ∈ F at hz
    refine ⟨_, hz.2, ‖z / I‖, norm_ne_zero_iff.mpr hz.1, ?_⟩
    rw [Complex.real_smul, ← mul_assoc, cis, Complex.norm_mul_exp_arg_mul_I,
      div_mul_cancel₀ _ I_ne_zero]
  refine ⟨T, hS.union (hS.preimage measurable_neg), ?_, ?_, ?_⟩
  · exact (hvolS.bot_lt.trans_le (measure_mono subset_union_left)).ne'
  · intro r hr z
    rcases lt_or_gt_of_ne hr with hn | hp
    · simpa only [neg_smul, hneg] using hpos (-r) (neg_pos.mpr hn) z
    · exact hpos r hp z
  · intro a ha b hb hz
    rcases hz with hz | hz
    · obtain ⟨θ, hθ, t, ht, h⟩ := repr (b - a) hz
      exact havoid θ hθ a ha b hb t ht h
    · obtain ⟨θ, hθ, t, ht, h⟩ := repr (-(b - a)) hz
      apply havoid θ hθ a ha b hb (-t) (neg_ne_zero.mpr ht)
      rw [neg_smul, ← h, neg_neg]

/-- The overlap score is Borel measurable in the angle. Disk support and bounds are not needed. -/
theorem measurable_score {f g : ℂ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (score f g) := by
  have hslice {u : ℂ → ℝ} (hu : Measurable u) :
      Measurable (fun p : ℝ × ℝ => slice u p.1 p.2) := by
    let point := fun q : (ℝ × ℝ) × ℝ => cis q.1.1 * ((q.1.2 : ℂ) + I * (q.2 : ℂ))
    have hpoint : Continuous point := by unfold point cis; fun_prop
    exact (hu.comp hpoint.measurable).stronglyMeasurable.integral_prod_right'.measurable
  exact ((hslice hf).mul (hslice hg)).stronglyMeasurable.integral_prod_right'.measurable

end HN11
