import FormalConjecturesUtil
import Submission.R16Palette

/-! # Plane-graph and measurable color-class adapters -/

namespace P2Analytic
open Set SimpleGraph MeasureTheory Filter

/-- From the actual unit-distance graph in the problem statement to the
unbundled plane on `ℂ`, without measurability assumptions. -/
theorem exists_proper_of_colorable {k : ℕ} (hc : (UnitDistancePlaneGraph Set.univ).Colorable k) :
    ∃ c : ℂ → Fin k, ∀ x y : ℂ, ‖x-y‖ = 1 → c x ≠ c y := by
  obtain ⟨C⟩ := hc
  let e := Complex.orthonormalBasisOneI.repr
  refine ⟨fun x ↦ C ⟨e x, mem_univ _⟩, fun x y hxy ↦ C.valid ?_⟩
  change dist (e x) (e y) = 1
  simpa only [e.dist_map, dist_eq_norm] using hxy

/-- For the displayed equality it suffices to eliminate proper colorings of ℂ. -/
theorem not_eq_five_of_no_proper
    (h : ¬ ∃ c : ℂ → Fin 5, ∀ x y : ℂ, ‖x-y‖ = 1 → c x ≠ c y) :
    (UnitDistancePlaneGraph Set.univ).chromaticNumber ≠ 5 := by
  intro heq
  apply h
  apply exists_proper_of_colorable
  apply chromaticNumber_le_iff_colorable.mp
  rw [heq]
  norm_num

/-- Choose disjoint Borel subsets of the exact color classes. Their union is
conull, and no edge lies in any one of them, not merely a.e. -/
theorem exists_borel_classes {k : ℕ} (c : ℂ → Fin k) (hc : AEMeasurable c volume)
    (hp : ∀ x y : ℂ, ‖x-y‖ = 1 → c x ≠ c y) :
    ∃ S : Fin k → Set ℂ, (∀ i, MeasurableSet (S i)) ∧ (∀ i, S i ⊆ c ⁻¹' {i}) ∧
      (Pairwise fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i x, x ∈ S i → ∀ y ∈ S i, ‖x-y‖ ≠ 1) ∧
      ∀ᵐ z ∂(volume : Measure ℂ), ∀ i, z ∈ S i ↔ c z = i := by
  choose S hsub hmeas hae using fun i : Fin k ↦
    (hc.nullMeasurableSet_preimage (measurableSet_singleton i)).exists_measurable_subset_ae_eq
  refine ⟨S, hmeas, hsub, ?_, ?_, ae_all_iff.mpr fun i ↦ ?_⟩
  · intro i j hij
    refine disjoint_left.mpr fun x hi hj ↦ hij ?_
    exact ((hsub i hi : c x = i)).symm.trans (hsub j hj)
  · intro i x hx y hy hdist
    exact hp _ _ hdist ((hsub i hx : c x = i).trans (hsub i hy : c y = i).symm)
  · filter_upwards [hae i] with x hx
    exact eq_iff_iff.mp hx

end P2Analytic
