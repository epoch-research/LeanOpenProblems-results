import Submission.E101.Process.Marked

/-! # Essential linear carriers of individual role laws -/
namespace E101.Process.StaticMarks
open MeasureTheory Set FitLaw
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}
  {A : Role → Type*} [∀ i, MeasurableSpace (A i)] (M : StaticMarks μ X A) (D : IsDrawing μ gap X)
  {b : ℕ} (φ : ∀ i, A i → Coeff b)

/-- Unlike `featureSpan`, this is the span of just *one* feature marginal. -/
def roleSpan (i : Role) : Submodule ℝ (Coeff b) := Submodule.span ℝ ((M.rho D i).map (φ i)).support

theorem ae_mem_roleSpan (mφ : ∀ i, Measurable (φ i)) (i : Role) :
    ∀ᵐ a ∂M.rho D i, φ i a ∈ M.roleSpan D φ i :=
  (ae_of_ae_map (mφ i).aemeasurable (Measure.support_mem_ae (μ := (M.rho D i).map (φ i)))).mono
    fun _ h => Submodule.subset_span h

theorem roleSpan_le_iff (mφ : ∀ i, Measurable (φ i)) (i : Role) (T : Submodule ℝ (Coeff b)) :
    M.roleSpan D φ i ≤ T ↔ ∀ᵐ a ∂M.rho D i, φ i a ∈ T := by
  refine ⟨fun h => (M.ae_mem_roleSpan D φ mφ i).mono fun _ ha => h ha, fun h => ?_⟩
  apply Submodule.span_le.mpr; apply Measure.support_subset_of_isClosed T.closed_of_finiteDimensional
  exact (ae_map_iff (mφ i).aemeasurable T.closed_of_finiteDimensional.measurableSet).mpr h

theorem featureSpan_eq_iSup : M.featureSpan D φ = ⨆ i, M.roleSpan D φ i := Submodule.span_iUnion _

variable [MeasurableConstVAdd Cell Ω]

/-- Exactly the fixed conull mark properties may be imposed at the true root.
Both singleton dominations refer to the same unconditioned drawing. -/
theorem ae_mem_iff_root (i : Role) {s : Set (A i)} (hs : MeasurableSet s) :
    (∀ᵐ a ∂M.rho D i, a ∈ s) ↔ (∀ᵐ z ∂μ, (X z).live 0 = true → M.code i z ∈ s) := by
  change _ ↔ ∀ᵐ z ∂μ, z ∈ liveEvent X 0 → M.code i z ∈ s
  rw [← ae_restrict_iff' (measurableSet_liveEvent D.measurable 0)]
  change _ ↔ ∀ᵐ z ∂rowMeasure μ X, M.code i z ∈ s
  have e : (∀ᵐ a ∂(rowMeasure μ X).map (M.code i), a ∈ s) ↔ _ :=
    ae_map_iff (M.measurable_code i).aemeasurable hs
  exact ⟨fun h => e.mp ((M.code_ac_rho D i).ae_le h), fun h => (M.single_ac D i).ae_le (e.mpr h)⟩

/-- Simultaneous over the countable cells; nothing is asserted at padding. -/
theorem ae_mem_iff_used (i : Role) {s : Set (A i)} (hs : MeasurableSet s) :
    (∀ᵐ a ∂M.rho D i, a ∈ s) ↔ (∀ᵐ z ∂μ, ∀ p, (X z).live p = true → M.mark z p i ∈ s) := by
  refine ⟨fun h => ?_, fun h => (M.ae_mem_iff_root D i hs).mpr (h.mono fun _ hz => hz 0)⟩
  exact M.ae_avoid_of_rho_null D i hs.compl (ae_iff.mp h) |>.mono fun _ hz p hl => not_not.mp (hz p hl)

end
end E101.Process.StaticMarks
