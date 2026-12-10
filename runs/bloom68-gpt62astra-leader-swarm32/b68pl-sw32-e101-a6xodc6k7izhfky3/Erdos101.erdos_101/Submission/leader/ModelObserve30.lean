import Submission.AtlasRoot15
import Submission.IntrinsicObserve30

/-! # Absolute observation on the stationary spatial model
Only relative charts are used.  The true-name geometry may be recoded by a
separate label type in every sample, and empty samples require no certificate. -/
namespace Erdos101.ModelObserve30
open Filter MeasureTheory AtlasRoot15 IntrinsicObserve30 AdelicSelector30
open scoped NumberField
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
universe a
variable {Ω K : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Lab : Ω → Type*} {d : ℕ}
variable [Field K] [NumberField K] [NeZero d] [MeasurableSpace K] [MeasurableSingletonClass K]
variable (C : SpatialPath15.Model Ω K (Fin 4) Lab d)

abbrev HotWorld (ω : Ω) := ∃ z,C.hot ω z

/-- Output of the actual frequency-catalogue bound on the true web. -/
def RowBook (ω : Ω) : Prop := ∃ U : Rows.{a} (C.hot ω) (vector C ω), U.Catalog (SpanPath15.box 0)

omit [MeasurableSpace Ω] [NumberField K] [NeZero d] [MeasurableSpace K] [MeasurableSingletonClass K] in
/-- Literal true-row recoding interface, in the rank-centered squares `C.patch`. -/
lemma rowBook_of_native {ω : Ω} {A : Type a} (B : MixedScene1.Web K (Fin d → K) A (C.Live ω))
    (hr : ∀ (e : C.Live ω) (i : Fin 4),B.q (B.row i e)=vector C ω e.1 i)
    (hc : ∀ l : ℕ, 0 < l → ∃ c : ℕ, ∀ᶠ n in atTop, ∃ P : Finset A,B.CapOn P ∧ P.card ≤ c*n ∧
      l*((C.patch ω n).filter fun e => ¬ B.Hit P e).card ≤ n^2) : RowBook.{a} C ω :=
  ⟨⟨A,B,hr⟩,hc⟩

omit [MeasurableSpace Ω] [NumberField K] [NeZero d] [MeasurableSpace K] [MeasurableSingletonClass K] in
/-- The orientation conversion from the actual native f489 relative atlas. -/
lemma forward {ω w : Ω} {h : AtlasRoot15.Site} (R : Rechart C h ω w) :
    ∃ B : Frame (Fin d) K,(∀ z,C.hot w z ↔ C.hot ω (z+h)) ∧ ∀ z i,C.hot w z →
      ∃ s : K, s ≠ 0 ∧ vector C w z i = s • (B.val.mulVec (vector C ω (z+h) i)) := by
  refine ⟨R.F⁻¹,fun z => by simpa only [add_comm z h] using R.hot z,?_⟩
  intro z i hz
  refine ⟨(R.unary z i : K)⁻¹,inv_ne_zero (R.unary z i).ne_zero,?_⟩
  have he := reverse_frame R.F (R.unary z i).ne_zero (R.change z hz i)
  simpa only [add_comm h z] using he

/-- Endpoint after the cofinite-place propagation estimate. The same relative
    rechart and Borel inputs used for `.ready` supply all stationarity needed
    for the normalized edge character. -/
theorem zero_model [IsFiniteMeasure μ] (A : SquareErgodic15.ZAction μ) (σ : K →+* ℝ) (sp : DirectionEnd1.Spatial)
    (hh : ∀ z, Measurable (C.hot · z)) (hq : ∀ z i,Measurable (fun ω => vector C ω z i))
    (ht : ∀ g,∀ᵐ ω ∂μ,Nonempty (Rechart C g ω (A.run g ω)))
    (hb : ∀ᵐ ω ∂μ,HotWorld C ω → RowBook.{a} C ω)
    (hs : ∀ᵐ ω ∂μ,HotWorld C ω → CofStd (RerootGap30.ofHot (C.hot ω) (vector C ω))) :
    μ {ω | C.hot ω 0} = 0 := by
  apply zero_hot C.hot (vector C) sp σ μ A.run A.preserves (fun z => (hh z).setOf)
    (fun z i a => (hq z i).eval) _ (SpanPath15.box 0) (fun r => ⟨_,SpanPath15.mem_own 0 r⟩) _ hb hs
  · intro g; exact (ht g).mono fun _ hr => forward C hr.some
  · intro r; rw [SpanPath15.box_card]; exact Nat.pow_le_pow_left (by omega) 2

end
end Erdos101.ModelObserve30
