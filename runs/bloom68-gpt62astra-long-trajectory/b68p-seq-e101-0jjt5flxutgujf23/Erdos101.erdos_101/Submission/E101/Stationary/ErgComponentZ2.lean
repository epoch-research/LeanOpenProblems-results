import Mathlib
import Submission.E101.Stationary.ErgComponentLaw

/-!
# The two-generator criterion for Mathlib's `ℤ × ℤ` action

When an additive action is already installed these equivalences let callers
use `VAddInvariantMeasure` and `ErgodicVAdd` directly. Otherwise one can
simply pass the two commuting measurable equivalences as functions. Neither
coordinate generator is required to be ergodic on its own.
-/

namespace E101.Stationary

open MeasureTheory Set Filter
open scoped Pointwise

variable {X : Type*} [MeasurableSpace X] [AddAction (ℤ × ℤ) X] [MeasurableConstVAdd (ℤ × ℤ) X]

private theorem z2_generates (H : AddSubgroup (ℤ × ℤ)) (ht : (1, 0) ∈ H) (hy : (0, 1) ∈ H) : H = ⊤ := by
  apply top_unique
  rintro ⟨a, b⟩ _
  simpa using H.add_mem (H.zsmul_mem ht a) (H.zsmul_mem hy b)

/-- Invariance under the unit generators is exactly invariance under the lattice action. -/
theorem pairInvariant_iff_z2 (μ : Measure X) :
    PairInvariant (((1, 0) : ℤ × ℤ) +ᵥ ·) (((0, 1) : ℤ × ℤ) +ᵥ ·) μ ↔ VAddInvariantMeasure (ℤ × ℤ) X μ := by
  constructor
  · intro h
    let H : AddSubgroup (ℤ × ℤ) := {
      carrier := {g | MeasurePreserving (fun x : X => g +ᵥ x) μ μ}
      zero_mem' := by
        change MeasurePreserving (fun x : X => (0 : ℤ × ℤ) +ᵥ x) μ μ
        simp only [zero_vadd]
        exact MeasurePreserving.id μ
      add_mem' := fun {a b} ha hb => by
        change MeasurePreserving (fun x : X => (a + b) +ᵥ x) μ μ
        simpa only [Function.comp_def, add_vadd] using! MeasurePreserving.comp ha hb
      neg_mem' := fun {a} ha => MeasurePreserving.symm (MeasurableEquiv.vadd a) ha }
    have hH : H = ⊤ := z2_generates H h.time h.space
    refine ⟨fun g s hs => ?_⟩
    have hg : g ∈ H := by simp [hH]
    exact (show MeasurePreserving (g +ᵥ ·) μ μ from hg).measure_preimage hs.nullMeasurableSet
  · intro _
    exact ⟨measurePreserving_vadd _ μ, measurePreserving_vadd _ μ⟩

/-- The generator-based conclusion of the decomposition is precisely ergodicity
of the full `ℤ²` action in Mathlib's sense. -/
theorem pairErgodic_iff_z2 (μ : Measure X) :
    PairErgodic (((1, 0) : ℤ × ℤ) +ᵥ ·) (((0, 1) : ℤ × ℤ) +ᵥ ·) μ ↔ ErgodicVAdd (ℤ × ℤ) X μ := by
  constructor
  · intro h
    refine (ergodicVAdd_iff _ _ _).2 ⟨(pairInvariant_iff_z2 μ).mp h.toPairInvariant, fun {s} hs ha => ?_⟩
    simpa only [eventuallyConst_set', ae_eq_empty, ae_eq_univ] using! h.trivial s hs (ha _) (ha _)
  · intro _
    refine ⟨(pairInvariant_iff_z2 μ).mpr inferInstance, fun s hs ht hy => ?_⟩
    let H := AddAction.aestabilizer (ℤ × ℤ) μ s
    have hinv {g : ℤ × ℤ} (hg : (g +ᵥ ·) ⁻¹' s =ᵐ[μ] s) : g ∈ H := by
      have hneg : -g ∈ H := by simpa only [AddAction.mem_aestabilizer, H, preimage_vadd] using hg
      simpa using H.neg_mem hneg
    have hC := AddAction.aeconst_of_aestabilizer_eq_top (ℤ × ℤ) hs.nullMeasurableSet
      (z2_generates H (hinv ht) (hinv hy))
    simpa only [eventuallyConst_set', ae_eq_empty, ae_eq_univ] using! hC

end E101.Stationary
