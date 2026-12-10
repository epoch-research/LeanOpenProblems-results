import Submission.E101.Model.CarrierSpan

/-! # Two different roles span the whole essential feature space

A statement on actual rows, not on the product of two role laws. No purity
or rank bound on the individual carriers is needed for this identity.
-/
namespace E101.Process.StaticMarks
open MeasureTheory FitLaw Set
noncomputable section

private theorem affine_mem_of_two {b : ℕ} (T : Submodule ℝ (Coeff b)) {u v : Coeff b} {x y : ℝ}
    (ne : x ≠ y) (hx : v - x • u ∈ T) (hy : v - y • u ∈ T) (t : ℝ) : v - t • u ∈ T := by
  have hu : u ∈ T := (T.smul_mem_iff (sub_ne_zero.mpr ne)).mp (by
    rw [sub_smul,show x • u - y • u = (v - y • u) - (v - x • u) by abel]
    exact T.sub_mem hy hx)
  have hv : v ∈ T := by simpa using T.add_mem hx (T.smul_mem x hu)
  exact T.sub_mem hv (T.smul_mem t hu)

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} {gap : ℝ} {X : Ω → Code} {A : Role → Type*} [∀ i, MeasurableSpace (A i)]
  (M : StaticMarks μ X A) (D : IsDrawing μ gap X) {b : ℕ} {φ : ∀ i, A i → Coeff b}

theorem sup_roleSpan (mφ : ∀ i, Measurable (φ i)) (aff : M.AffineOnRows φ) {i j : Role} (ne : i ≠ j) :
    M.roleSpan D φ i ⊔ M.roleSpan D φ j = M.featureSpan D φ := by
  let V := M.roleSpan D φ
  let T := V i ⊔ V j
  have root k : ∀ᵐ z ∂μ, (X z).live 0 = true → φ k (M.code k z) ∈ V k :=
    (M.ae_mem_iff_root D k ((V k).closed_of_finiteDimensional.measurableSet.preimage (mφ k))).mp
      (M.ae_mem_roleSpan D φ mφ k)
  rw [M.featureSpan_eq_iSup]; refine le_antisymm (sup_le (le_iSup V i) (le_iSup V j)) (iSup_le fun k => ?_)
  apply (M.roleSpan_le_iff D φ mφ k T).mpr
  apply (M.ae_mem_iff_root D k (T.closed_of_finiteDimensional.measurableSet.preimage (mφ k))).mpr
  filter_upwards [root i,root j,aff,M.speed_eq] with z hi hj ha hs hl
  obtain ⟨u,v,h⟩ := ha hl
  have diff : (X z).vel (0,i) ≠ (X z).vel (0,j) := by
    rw [← hs 0 i hl,← hs 0 j hl]; exact M.transverse_of_ne i j ne _ _
  change φ k (M.code k z) ∈ T; rw [h k]
  apply affine_mem_of_two T diff
  · rw [← h i]; exact (le_sup_left : V i ≤ T) (hi hl)
  · rw [← h j]; exact (le_sup_right : V j ≤ T) (hj hl)

end
end E101.Process.StaticMarks
