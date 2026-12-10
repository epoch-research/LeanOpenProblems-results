import Submission.HN.HNM.Shadow
import Submission.HN.HNM.Min
import Submission.HN.HNM.Circle

/-! # From defect-free measurable unit-distance classes to disjoint dense opens

This is a same-palette regularization; no regularity of an arbitrary coloring is
presumed. The measurable input is an essential cover without a joint needle defect.
-/

open MeasureTheory Set Topology

namespace HNM

/-- Disjoint open unit-distance-independent classes with dense union can be obtained
from a measurable packing. -/
theorem exists_dense_opens {S : CircleLaw} {k : ℕ} (P : Pack S k) :
    ∃ U : Fin k → Set ℂ, (∀ i, IsOpen (U i)) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧ Dense (⋃ i, U i) ∧
      ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, ‖x - y‖ ≠ 1 := by
  obtain ⟨F,Q,hc,hs,hm⟩ := minimal_exists P
  refine ⟨fun i => interior (F i), fun _ => isOpen_interior,
    fun _ _ hij => (interior_disjoint_support hc hs hm hij).mono_right interior_subset, ?_, ?_⟩
  · have hcov : ∀ᵐ x ∂(volume : Measure ℂ), x∈⋃ i,F i := by
      filter_upwards [Q.cover, ae_all_iff.2 hs] with x hx hy
      obtain ⟨i, hxi⟩ := hx
      exact mem_iUnion.2 ⟨i, hy i hxi⟩
    have hd := Measure.dense_of_ae hcov
    have heq : (⋃ i,F i) = univ := (isClosed_iUnion_of_finite hc).closure_eq ▸ hd.closure_eq
    exact isOpen_univ.isGδ.dense_iUnion_interior_of_closed dense_univ hc (le_of_eq heq.symm)
  · intro i x hx y hy hxy
    have he := support_safe hc hs hm hy (x-y) hxy
    exact he (by simpa using interior_subset hx)

/-- A convenient fixed-law input for the ordinary-to-measurable leg. -/
theorem exists_dense_opens_of_measurable_classes {k : ℕ} (A : Fin k → Set ℂ)
    (hA : ∀ i, MeasurableSet (A i)) (hcov : ∀ᵐ x ∂(volume : Measure ℂ), ∃ i, x∈A i)
    (hfree : ∀ i, ∀ᵐ u ∂circleLaw.σ, ∀ᵐ x ∂(volume : Measure ℂ), ¬(x∈A i ∧ x+u∈A i)) :
    ∃ U : Fin k → Set ℂ, (∀ i, IsOpen (U i)) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧ Dense (⋃ i, U i) ∧
      ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, ‖x - y‖ ≠ 1 :=
  exists_dense_opens (S:=circleLaw) ⟨A,hA,hcov,hfree⟩

end HNM

