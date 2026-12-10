import Submission.HN.HNM.Open
import Submission.HN.ResearchDense4.Base

/-! # Adapter from the measurable-profile API directly to the regular chart API -/

open MeasureTheory Set Topology
namespace HNM

/-- Interior of each minimal support is already regular open. -/
theorem pack_has_chart {S : CircleLaw} (P : Pack S 5) : Nonempty HN4.Chart := by
  obtain ⟨F,Q,hc,hs,hm⟩ := minimal_exists P
  have hcov : ∀ᵐ x ∂(volume : Measure ℂ), x∈⋃ i,F i := by
    filter_upwards [Q.cover, ae_all_iff.2 hs] with x hx hy
    obtain ⟨i, hxi⟩ := hx
    exact mem_iUnion.2 ⟨i, hy i hxi⟩
  have hd := Measure.dense_of_ae hcov
  have heq : (⋃ i,F i) = univ := (isClosed_iUnion_of_finite hc).closure_eq ▸ hd.closure_eq
  refine ⟨{
    U := fun i => interior (F i)
    opened := fun _ => isOpen_interior
    regular := fun i => le_antisymm (interior_mono (closure_minimal interior_subset (hc i)))
      (interior_maximal subset_closure isOpen_interior)
    disj := fun i j hij => (interior_disjoint_support hc hs hm hij).mono_right interior_subset
    dense := isOpen_univ.isGδ.dense_iUnion_interior_of_closed dense_univ hc (le_of_eq heq.symm)
    proper := ?_ }⟩
  intro i x y hx hy hxy
  have he := support_safe hc hs hm hy (x-y) (dist_eq_norm x y ▸ hxy)
  exact he (by simpa using interior_subset hx)

end HNM

