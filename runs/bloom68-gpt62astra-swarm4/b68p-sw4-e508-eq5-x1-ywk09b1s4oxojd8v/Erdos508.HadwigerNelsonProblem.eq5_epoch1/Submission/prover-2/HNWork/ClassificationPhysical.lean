import Submission.HNWork.ClassificationSector
import Submission.HNWork.Micro

/-! # Physical continuity on the common sector

One difference test works for *every* chord of two unit directions. Thus a
normalized nonphysical part cannot have the dominated small marginal supplied
by the common sector: bounded micro-averaging would miss that very closed set. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal NNReal
namespace HNWork.Classification
open HNWork.Stationary HNWork.Dual HNWork.GaussianTower HNWork.Micro

private theorem uniform_chord_test (ν : Measure YΩ) [IsProbabilityMeasure ν]
    (hν : RotationInvariant ν) {σ : Measure GD.Y} [IsFiniteMeasure σ] (hσ : GD.Small σ)
    {c : ℝ≥0∞} (hc : c ≠ ∞) (hd : marginal ν 1 ≤ c • σ) :
    ∃ C : Set GD.Y, IsClosed C ∧ haar B C < ((1/2 : ℝ≥0) : ℝ≥0∞) ∧
      ∀ t : Ω, ‖t‖ ≤ 2 → ((1/2 : ℝ≥0) : ℝ≥0∞) < ν (P t ⁻¹' C) := by
  let η : ℝ≥0 := 1/8
  let d : ℝ≥0 := 1/2
  have hη : (η : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by norm_num [η] : η ≠ 0)
  have htot : (d : ℝ≥0∞) + ((η : ℝ≥0∞) + η) < 1 := by
    exact_mod_cast (by norm_num [η,d] : d + (η + η) < 1)
  obtain ⟨ε,hε,hsmall⟩ := ENNReal.exists_pos_mul_lt hc hη
  obtain ⟨A,D,C,hA,hD,hC,ha,hd',hhaar,hsub⟩ := GD.exists_joinTest σ σ hσ hσ hε
    (show (0 : ℝ≥0∞) < d by exact_mod_cast (by norm_num [d] : 0 < d))
  have herr (u : U) {E : Set GD.Y} (hE : MeasurableSet E) (he : σ E < ε) :
      ν (dualRotate u ⁻¹' (P 1 ⁻¹' E)) < η := calc
    _ = ν (P 1 ⁻¹' E) := (hν u).measure_preimage ((continuous_P 1).measurable hE).nullMeasurableSet
    _ = marginal ν 1 E := (Measure.map_apply (continuous_P 1).measurable hE).symm
    _ ≤ (c • σ) E := hd E
    _ = σ E * c := mul_comm _ _
    _ ≤ ε * c := mul_le_mul_left he.le _
    _ < η := hsmall
  refine ⟨C,hC,hhaar,fun t ht ↦ ?_⟩
  obtain ⟨u,v,hch⟩ := P_unit_chord t ht
  let L := dualRotate u ⁻¹' (P 1 ⁻¹' Aᶜ)
  let R := dualRotate v ⁻¹' (P 1 ⁻¹' Dᶜ)
  have hcover : univ ⊆ P t ⁻¹' C ∪ (L ∪ R) := by
    intro x _
    by_cases hu : P 1 (dualRotate u x) ∈ A
    · by_cases hv : P 1 (dualRotate v x) ∈ D
      · exact Or.inl (by simpa only [mem_preimage, hch] using hsub _ hu _ hv)
      · exact Or.inr (Or.inr hv)
    · exact Or.inr (Or.inl hu)
  by_contra! hle
  apply htot.not_ge
  calc
    (1 : ℝ≥0∞) = ν univ := measure_univ.symm
    _ ≤ _ := (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add hle
      ((measure_union_le _ _).trans (add_le_add (herr u hA.compl ha).le (herr v hD.compl hd').le))))

variable {μ : Measure YΩ} [IsFiniteMeasure μ]

/-- No nonphysical mass survives on the common atomic sector. -/
theorem ae_continuous_on_sector (hμ : RotationInvariant μ) :
    ∀ᵐ x ∂μ.restrict (event μ 1), Continuous x.val := by
  apply mem_ae_iff.mpr
  change (μ.restrict (event μ 1)) Physᶜ = 0
  rw [Measure.restrict_apply measurableSet_Phys.compl, inter_comm]
  by_contra hmass
  let S := event μ 1 ∩ Physᶜ
  let q := μ.restrict S
  have hq : q univ ≠ 0 := by simpa only [q,S,Measure.restrict_apply_univ] using hmass
  let c := (q univ)⁻¹
  have hc : c ≠ ∞ := ENNReal.inv_ne_top.mpr hq
  let ν : ProbabilityMeasure YΩ := ⟨c • q, ⟨ENNReal.inv_mul_cancel hq (measure_ne_top _ _)⟩⟩
  have hs : MeasurableSet S := (measurableSet_event _ _).inter measurableSet_Phys.compl
  have hi : RotationInvariant (ν : Measure YΩ) := by
    intro u
    have hP : dualRotate u ⁻¹' Phys = Phys := Set.ext (scale_mem_Phys_iff (unit_ne_zero u))
    have he : dualRotate u ⁻¹' S =ᵐ[μ] S := by
      dsimp only [S]; rw [preimage_inter, preimage_compl, hP]
      exact (preimage_event_one_ae hμ u).inter EventuallyEq.rfl
    have hr := (hμ u).restrict_preimage hs
    rw [Measure.restrict_congr_set he] at hr
    exact hr.smul_measure c
  have hdom : marginal (ν : Measure YΩ) 1 ≤ c • onLaw μ 1 := by
    change (c • q).map (P 1) ≤ _
    rw [Measure.map_smul]
    have hm : q.map (P 1) ≤ onLaw μ 1 := Measure.map_mono
      (μ.restrict_mono_set (show S ⊆ event μ 1 from inter_subset_left)) (continuous_P _).measurable
    intro E; exact mul_le_mul_right (hm E) c
  have hnon : (ν : Measure YΩ) Phys = 0 := by
    have he : Phys ∩ S = ∅ := eq_empty_iff_forall_notMem.mpr fun _ ⟨hx,_,hn⟩ ↦ hn hx
    change (c • μ.restrict S) Phys = 0
    rw [Measure.smul_apply, Measure.restrict_apply measurableSet_Phys, he, measure_empty, smul_zero]
  obtain ⟨C,hC,hhaar,hch⟩ := uniform_chord_test _ hi (small_onLaw hμ 1) hc hdom
  obtain ⟨n,k,hk⟩ := (eventually_exists_projection_closed_lt ν hnon hC hhaar).exists
  exact (hch _ (norm_t_le_two n k)).not_gt hk

end HNWork.Classification
