import Submission.Masks29.Saturation
import Submission.Masks29.MeasureAdapter

/-!
# Join of the Borel-mask and radial-mass interfaces
-/

open Set MeasureTheory Filter Function Measure24
namespace Reg29

theorem one_le_sum_shells (M : Fin 5 → Set ℂ) (hM : ∀ i, MeasurableSet (M i))
    (hc : ∀ᵐ x : ℂ, ∃ i, x ∈ M i) : ∀ᵐ x : ℂ, 1 ≤ ∑ i, g (M i) x := by
  have hm : MeasurableSet {v : ℂ × ℝ | ∃ i, v.1 + α v.2 ∈ M i} := by
    rw [show {v : ℂ × ℝ | ∃ i, v.1 + α v.2 ∈ M i} =
      ⋃ i, (fun v : ℂ × ℝ => v.1 + α v.2) ⁻¹' M i by ext; simp]
    exact MeasurableSet.iUnion fun i => (hM i).preimage
      (measurable_fst.add (continuous_α.measurable.comp measurable_snd))
  have h' : ∀ᵐ x : ℂ, ∀ᵐ t ∂σ, ∃ i, x + α t ∈ M i :=
    (Measure.ae_ae_comm hm).mpr (.of_forall fun t => (measurePreserving_add_right volume (α t)).quasiMeasurePreserving.ae hc)
  filter_upwards [h'] with x hx
  let S (i : Fin 5) := {t : ℝ | x + α t ∈ M i}
  have he : (⋃ i, S i) =ᵐ[σ] univ := by
    filter_upwards [hx] with t ht
    exact propext ⟨fun _ => trivial, fun _ => mem_iUnion.mpr ht⟩
  calc
    1 = σ.real (⋃ i, S i) := by simp [measureReal_congr he]
    _ ≤ ∑ i, σ.real (S i) := measureReal_iUnion_fintype_le _
    _ = _ := rfl

/-- This is the join on `ColorCov23.HasConullMasks`'s three fields. The enlargement
`M` of each `A` needs to be independent only in the `dx dσ` sense. Their extra uniform
regularity is only an a.e. *upper-semicontinuous* representative of the shell mass. -/
theorem regular_of_enlargements
    (A : Fin 5 → Set ℂ) (hc : ∀ᵐ x : ℂ, ∃ i, x ∈ A i)
    (hi : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≠ 1)
    (M : Fin 5 → Set ℂ) (hM : ∀ i, MeasurableSet (M i))
    (hAM : ∀ i, ∀ᵐ x : ℂ, x ∈ A i → x ∈ M i) (hind : ∀ i, AEIndependent (M i))
    (hU : ∀ i, ∃ h : ℂ → ℝ, UpperSemicontinuous h ∧ g (M i) =ᵐ[volume] h) :
    ∃ O : Fin 5 → Set ℂ, (∀ i, IsOpen (O i)) ∧ Dense (⋃ i, O i) ∧ Pairwise (Disjoint on O) ∧
      ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1 := by
  classical
  let X := {x : ℂ | ∃ i, x ∈ A i}
  let c (x : ℂ) := if H : x ∈ X then Classical.choose H else (0 : Fin 5)
  have hA : ∀ x ∈ X, x ∈ A (c x) := fun x hx => by
    simp only [c, dif_pos hx]; exact Classical.choose_spec hx
  have proper : ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → c x ≠ c y := by
    intro x hx y hy hxy heq
    exact hi (c y) _ (heq ▸ hA _ hx) _ (hA _ hy) hxy
  have hcontain : ∀ᵐ x : ℂ, ∀ i, x ∈ A i → x ∈ M i := Filter.eventually_all.mpr hAM
  have hmc : ∀ᵐ x : ℂ, x ∈ M (c x) := by
    filter_upwards [hc,hcontain] with x hx ha
    exact ha _ (hA _ hx)
  choose h hu heq using hU
  apply regular_of_ae_masks (X := X) hc c proper (fun i => g (M i)) h hu heq
  · have hz : ∀ᵐ x : ℂ, ∀ i, x ∈ M i → g (M i) x = 0 :=
      Filter.eventually_all.mpr fun i => (aeIndependent_iff_g_zero _).mp (hind i)
    filter_upwards [hmc,hz] with x hx hs
    exact hs _ hx
  · exact one_le_sum_shells M hM (hmc.mono fun x hx => ⟨_,hx⟩)
  · exact fun i => g_le_half (hM i) (hind i)
  · intro i W hW hn he
    exact noOpenSat_of_isOpen (hM i) (hind i) hW hn ((ae_restrict_iff' hW.measurableSet).mpr he)

end Reg29
#print axioms Reg29.regular_of_enlargements
