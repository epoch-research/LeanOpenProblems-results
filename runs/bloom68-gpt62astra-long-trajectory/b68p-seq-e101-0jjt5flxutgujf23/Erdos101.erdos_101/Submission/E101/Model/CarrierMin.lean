import Submission.E101.Model.CarrierMask
import Submission.E101.Model.CarrierSpan

/-! # Simultaneous purification by one integer minimum -/
namespace E101.Model
open Process Stationary MeasureTheory Set Module
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}
  {A : Role → Type*} [∀ i, MeasurableSpace (A i)] (D : IsDrawing μ gap X) (M : StaticMarks μ X A)
  {b : ℕ} (φ : ∀ i, A i → FitLaw.Coeff b)

/-- Purity before reducing coordinates. The test is even for arbitrary linear
subspaces, not just kernels of nonzero ambient functionals. -/
def SubspacePure : Prop := ∀ i (T : Submodule ℝ (FitLaw.Coeff b)),
  M.roleSpan D φ i ≤ T ∨ ∀ᵐ a ∂M.rho D i, φ i a ∉ T

/-- Minimize the sum of the four *marginal* dimensions over positive masks.
A charged proper cut at a minimizing mask gives a new positive competitor;
it need not preserve the first representatives or the mass of other roles. -/
theorem exists_subspacePure (mφ : ∀ i, Measurable (φ i)) :
    ∃ H : RowMask D, SubspacePure H.drawing (H.marks M) φ := by
  classical
  let V (H : RowMask D) := (H.marks M).roleSpan H.drawing φ
  let weight (H : RowMask D) := ∑ i, finrank ℝ (V H i)
  let _ : Nonempty (RowMask D) := ⟨RowMask.full D⟩
  let H := Function.argmin weight
  refine ⟨H,fun i T => or_iff_not_imp_left.mpr fun bad => ?_⟩
  let s := φ i ⁻¹' (T : Set (FitLaw.Coeff b))
  have ms : MeasurableSet s := T.closed_of_finiteDimensional.measurableSet.preimage (mφ i)
  change ∀ᵐ a ∂(H.marks M).rho H.drawing i, a ∉ s
  apply measure_eq_zero_iff_ae_notMem.mp
  by_contra pos
  obtain ⟨K,hK⟩ := H.exists_select M i ms pos
  have ac := H.rho_ac_of_sub M K (fun z hz => ((hK z 0).mp hz).1)
  have le (j : Role) : V K j ≤ V H j := ((K.marks M).roleSpan_le_iff K.drawing φ mφ j _).mpr
    ((ac j).ae_le ((H.marks M).ae_mem_roleSpan H.drawing φ mφ j))
  have inside : V K i ≤ T := by
    apply ((K.marks M).roleSpan_le_iff K.drawing φ mφ i T).mpr
    exact ((K.marks M).ae_mem_iff_root K.drawing i ms).mpr
      (.of_forall fun z hz => ((hK z 0).mp hz).2)
  have lt : V K i < V H i := lt_iff_le_not_ge.mpr ⟨le i,fun rev => bad (rev.trans inside)⟩
  exact Function.not_lt_argmin weight K (show weight K < weight H from Finset.sum_lt_sum
    (fun j _ => Submodule.finrank_mono (le j)) ⟨i,Finset.mem_univ _,Submodule.finrank_lt_finrank_of_lt lt⟩)

end
end E101.Model
