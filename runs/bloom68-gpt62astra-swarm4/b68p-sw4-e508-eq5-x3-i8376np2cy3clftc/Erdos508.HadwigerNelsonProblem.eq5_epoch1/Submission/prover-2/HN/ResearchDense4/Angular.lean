import Submission.HN.ResearchDense4.AngularFive
import Submission.HN.ResearchDense4.AngularComplementary


namespace HN4.Chart
open Set Angular Metric

theorem angular_card_le_four (C : Chart) (p : Plane) : (C.L p).card ≤ 4 := by
  have h : (C.L p).card ≤ 5 := Finset.card_le_univ _
  have hn := C.no_fivefold p; omega

theorem allContact_iff_closed_unit_contacts (C : Chart) (p : Plane) :
    C.AllContact p ↔ ∀ i ∈ C.L p, ∃ x ∈ sphere p 1, x ∈ C.F i := by
  constructor
  · intro h i hi; obtain ⟨v,hv⟩ := h i hi
    exact ⟨p+↑v,by simp [Circle.norm_coe], C.mem_L.mp hv⟩
  · intro h i hi; obtain ⟨z,hz,hz'⟩ := h i hi
    obtain ⟨v,rfl⟩ := rim_witness (p := p) (z := z) (mem_sphere.mp hz)
    exact ⟨v,C.mem_L.mpr hz'⟩
end HN4.Chart
