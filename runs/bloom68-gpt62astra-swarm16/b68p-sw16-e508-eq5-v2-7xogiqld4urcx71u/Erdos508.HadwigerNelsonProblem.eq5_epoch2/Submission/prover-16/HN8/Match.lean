import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Submission.P6Aux.KernelScaling

/-!
# Rotation matching for finite families of real angles

The shifts are translations on `ℝ`, not rotations modulo `2π`.
For a Lebesgue-measurable set of finite volume the preimage under a translation varies
continuously in measure. Thus a finite family of small changes of shifts loses
at most a sum of errors tending to zero.
-/

namespace HN8

open Set Filter MeasureTheory
open scoped Topology ENNReal symmDiff Real

private theorem tendsto_volume_shift_symmDiff {M : Set ℝ} (hM : NullMeasurableSet M volume)
    (hfin : volume M ≠ ∞) (a : ℝ) :
    Tendsto (fun b : ℝ ↦ volume (((fun θ : ℝ ↦ θ + b) ⁻¹' M) ∆
        ((fun θ : ℝ ↦ θ + a) ⁻¹' M))) (𝓝 a) (𝓝 0) := by
  let τ : C(ℝ, C(ℝ, ℝ)) := ContinuousMap.curry
    ⟨fun p : ℝ × ℝ ↦ p.2 + p.1, continuous_snd.add continuous_fst⟩
  have hτ (b : ℝ) : MeasurePreserving (τ b) volume volume :=
    measurePreserving_add_right volume b
  exact tendsto_measure_symmDiff_preimage_nhds_zero (f := fun b : ℝ ↦ τ b) (g := τ a)
    (μ := volume) (ν := volume) (s := M) (τ.continuous.tendsto a)
    (.of_forall hτ) (hτ a) hM hfin

/-- A positive-volume finite intersection of translates stays positive under
simultaneous perturbations converging to the original shifts along any filter. -/
theorem eventually_volume_match_pos {M : Set ℝ} (hM : NullMeasurableSet M volume)
    (hfin : volume M ≠ ∞) {ι E : Type*} [Finite ι] {l : Filter E}
    {α : ι → ℝ} {β : ι → E → ℝ} (hβ : ∀ i, Tendsto (β i) l (𝓝 (α i)))
    (hpos : 0 < volume {θ : ℝ | θ ∈ M ∧ ∀ i, θ + α i ∈ M}) :
    ∀ᶠ e in l, 0 < volume {θ : ℝ | θ ∈ M ∧ ∀ i, θ + β i e ∈ M} := by
  classical
  let := Fintype.ofFinite ι
  let A := {θ : ℝ | θ ∈ M ∧ ∀ i, θ + α i ∈ M}
  let B (e : E) := {θ : ℝ | θ ∈ M ∧ ∀ i, θ + β i e ∈ M}
  let D (e : E) (i : ι) := ((fun θ : ℝ ↦ θ + β i e) ⁻¹' M) ∆
    ((fun θ : ℝ ↦ θ + α i) ⁻¹' M)
  have hD (i : ι) : Tendsto (fun e ↦ volume (D e i)) l (𝓝 0) :=
    (tendsto_volume_shift_symmDiff hM hfin (α i)).comp (hβ i)
  have hsum : Tendsto (fun e ↦ ∑ i, volume (D e i)) l (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset ι) (fun i _ ↦ hD i)
  change 0 < volume A at hpos
  change ∀ᶠ e in l, 0 < volume (B e)
  filter_upwards [hsum.eventually_lt_const hpos] with e he
  have hcover : A ⊆ B e ∪ ⋃ i, D e i := by
    rintro θ ⟨hθ, hα⟩
    by_cases h : ∀ i, θ + β i e ∈ M
    · exact Or.inl ⟨hθ, h⟩
    · obtain ⟨i, hi⟩ := not_forall.mp h
      exact Or.inr (mem_iUnion.mpr ⟨i, Or.inr ⟨hα i, hi⟩⟩)
  have hle : volume A ≤ volume (B e) + ∑ i, volume (D e i) :=
    (measure_mono hcover).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (measure_iUnion_fintype_le volume (D e))))
  apply pos_iff_ne_zero.mpr
  intro hz
  exact he.not_ge (by simpa only [hz, zero_add] using hle)

/-- For every positive cutoff `ε`, there is a positive shift below both `ε`
and `1/16` whose overlap with `M` has positive volume. -/
theorem exists_small_shift_volume_inter_pos {M : Set ℝ} (hM : NullMeasurableSet M volume)
    (hfin : volume M ≠ ∞) (hpos : 0 < volume M) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ δ < 1 / 16 ∧
      0 < volume (M ∩ (fun θ : ℝ ↦ θ + δ) ⁻¹' M) := by
  have hnear : ∀ᶠ δ : ℝ in 𝓝 0, 0 < volume {θ : ℝ | θ ∈ M ∧ θ + δ ∈ M} := by
    simpa using eventually_volume_match_pos hM hfin
      (α := fun _ : Unit ↦ 0) (β := fun _ : Unit ↦ id) (fun _ ↦ tendsto_id)
      (by simpa using hpos)
  have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < ε ∧ δ < 1 / 16 ∧
      0 < volume (M ∩ (fun θ : ℝ ↦ θ + δ) ⁻¹' M) := by
    filter_upwards [Ioo_mem_nhdsGT hε, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 16 by norm_num),
      hnear.filter_mono nhdsWithin_le_nhds] with δ hδε hδ16 hδ
    exact ⟨hδε.1, hδε.2, hδ16.2, hδ⟩
  exact h.exists

/-- If the two shifts `0` and `δ` have positive overlap, every finite family
starting at those shifts still matches on a positive-volume set of angles for
all sufficiently small complex displacements `e`. -/
theorem eventually_volume_match_pos_of_pair {M : Set ℝ} (hM : NullMeasurableSet M volume)
    (hfin : volume M ≠ ∞) {δ : ℝ}
    (hδ : 0 < volume (M ∩ (fun θ : ℝ ↦ θ + δ) ⁻¹' M))
    {ι : Type*} [Finite ι] (α : ι → ℝ) (β : ι → ℂ → ℝ)
    (hα : ∀ i, α i ∈ ({0, δ} : Set ℝ)) (hcont : ∀ i, ContinuousAt (β i) 0)
    (hzero : ∀ i, β i 0 = α i) :
    ∀ᶠ e : ℂ in 𝓝 0, 0 < volume {θ : ℝ | θ ∈ M ∧ ∀ i, θ + β i e ∈ M} := by
  apply eventually_volume_match_pos hM hfin (α := α)
    (fun i ↦ by simpa only [← hzero i] using (hcont i).tendsto)
  refine lt_of_lt_of_le hδ (measure_mono ?_)
  rintro θ ⟨hθ, hθδ⟩
  refine ⟨hθ, fun i ↦ ?_⟩
  rcases hα i with hi | hi
  · simpa only [hi, add_zero] using hθ
  · simpa only [Set.mem_singleton_iff.mp hi, mem_preimage] using hθδ

/-- Rotation matching in the angle window `(-π, π]`. The shift can be chosen
before the index type, the initial angles, and their perturbations. -/
theorem exists_small_rotation_match {M : Set ℝ} (hM : MeasurableSet M)
    (hsub : M ⊆ Ioc (-π) π) (hpos : 0 < volume M) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ δ < 1 / 16 ∧
      0 < volume (M ∩ (fun θ : ℝ ↦ θ + δ) ⁻¹' M) ∧
      ∀ {ι : Type*} [Finite ι] (α : ι → ℝ) (β : ι → ℂ → ℝ),
        (∀ i, α i ∈ ({0, δ} : Set ℝ)) → (∀ i, ContinuousAt (β i) 0) →
        (∀ i, β i 0 = α i) →
        ∀ᶠ e : ℂ in 𝓝 0, 0 < volume {θ : ℝ | θ ∈ M ∧ ∀ i, θ + β i e ∈ M} := by
  have hfin : volume M ≠ ∞ := ne_top_of_le_ne_top (by simp [Real.volume_Ioc]) (measure_mono hsub)
  obtain ⟨δ, h0, hε', h16, hδ⟩ :=
    exists_small_shift_volume_inter_pos hM.nullMeasurableSet hfin hpos hε
  exact ⟨δ, h0, hε', h16, hδ,
    fun α β ↦ eventually_volume_match_pos_of_pair hM.nullMeasurableSet hfin hδ α β⟩

end HN8
