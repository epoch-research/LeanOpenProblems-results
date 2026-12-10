import Submission.Scratch.FolnerLaw21

/-! Translation occupancy for arbitrarily chosen labels on actual affine lines. -/
noncomputable section
open E101Folner Filter MeasureTheory Set Function
open scoped ENNReal Topology
namespace E101Strip

abbrev Plane := ℝ × ℝ
/-- For the original graph `y=m*x+b`, the origin sees it under the translation
by `t` in a vertical strip of width two at all times in this parallelogram. -/
def slab (R m b : ℝ) : Set Plane := {t | t.1 ∈ Icc (-R) R ∧ |b + m * t.1 - t.2| ≤ 1}

theorem measurableSet_slab (R m b : ℝ) : MeasurableSet (slab R m b) := by
  exact (measurable_fst measurableSet_Icc).inter (measurableSet_le
    (show Measurable (fun t : Plane => |b + m*t.1-t.2|) by fun_prop) measurable_const)

theorem volume_slab (R m b : ℝ) : volume (slab R m b) = ENNReal.ofReal (4*R) := by
  classical
  change (volume.prod volume) (slab R m b) = _
  rw [Measure.prod_apply (measurableSet_slab R m b)]
  have heq : (fun x => volume (Prod.mk x ⁻¹' slab R m b)) =
      (Icc (-R) R).indicator (fun _ => ENNReal.ofReal 2) := by
    ext1 x
    by_cases h : x ∈ Icc (-R) R
    · rw [indicator_of_mem h]
      have hst : Prod.mk x ⁻¹' slab R m b = Icc (b+m*x-1) (b+m*x+1) := by
        ext y
        change (x ∈ Icc (-R) R ∧ |b+m*x-y| ≤ 1) ↔ _
        rw [and_iff_right h, abs_le]
        change _ ↔ _ ≤ y ∧ y ≤ _
        constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
      rw [hst, Real.volume_Icc]; congr 1; ring
    · have hst : Prod.mk x ⁻¹' slab R m b = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy; exact h hy.1
      simp [hst, h]
  rw [heq, lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

theorem slab_subset_box {M R m b : ℝ} (hR : 1 ≤ R) (hM : 0 ≤ M) (hm : |m| ≤ M) (hb : |b| ≤ R) :
    slab R m b ⊆ box ((M+2)*R) := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  have hx' : |x| ≤ R := abs_le.mpr hx
  have hm' : |m*x| ≤ M*R := abs_mul m x ▸ mul_le_mul hm hx' (abs_nonneg _) hM
  have hb' := abs_le.mp hb
  have hmx := abs_le.mp hm'
  have hxy := abs_le.mp hy
  have MR : 0 ≤ M*R := mul_nonneg hM (by linarith)
  constructor <;> constructor <;> dsimp at * <;> nlinarith [hx.1,hx.2]

/-- At least `4R` translation area is contributed by each eligible distinct label;
no disjointness is required, and several tags may have the same underlying graph. -/
theorem occupation_area {I : Type*} {M R : ℝ} {b m : I → ℝ} (S : Finset I)
    (hR : 1 ≤ R) (hM : 0 ≤ M) (hm : ∀ i ∈ S, |m i| ≤ M) (hb : ∀ i ∈ S, |b i| ≤ R)
    (f : Plane → ℝ≥0∞)
    (hf : ∀ t ∈ box ((M+2)*R), ∑ i ∈ S, (slab R (m i) (b i)).indicator 1 t ≤ f t) :
    ENNReal.ofReal (4*R) * S.card ≤ ∫⁻ t in box ((M+2)*R), f t := by
  classical
  let B := box ((M+2)*R)
  calc
    _ = ∑ i ∈ S, volume (slab R (m i) (b i)) := by simp [volume_slab, mul_comm]
    _ = ∑ i ∈ S, ∫⁻ t in B, (slab R (m i) (b i)).indicator (1 : Plane → ℝ≥0∞) t := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [lintegral_indicator_one (measurableSet_slab ..),
        Measure.restrict_apply (measurableSet_slab ..), inter_eq_left.2 (slab_subset_box hR hM (hm i hi) (hb i hi))]
    _ = _ := (lintegral_finsetSum _ fun i _ => measurable_const.indicator (measurableSet_slab ..)).symm
    _ ≤ _ := by
      apply lintegral_mono_ae
      exact (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono hf

end E101Strip
