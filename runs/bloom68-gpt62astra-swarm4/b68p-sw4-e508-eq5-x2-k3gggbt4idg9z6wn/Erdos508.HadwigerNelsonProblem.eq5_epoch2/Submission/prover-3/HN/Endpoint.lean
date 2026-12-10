import Submission.HN.Availability

namespace HN
open MeasureTheory Set

/-- All the remaining local geometric content is isolated in this interface: it
quantifies over disjoint Borel unit-independent sets covering almost every site.
The graph in it is the nearby positive-area graph, not an arm of positive
area on one prescribed circle. -/
def LocalFiveForest : Prop := ∀ C : Ink → Set Plane,
    (∀ i, MeasurableSet (C i)) → Pairwise (fun i j ↦ Disjoint (C i) (C j)) →
    (∀ i, Independent (C i)) → (∀ᵐ x ∂volume, ∃ i, x ∈ C i) →
    ∀ p, (availGraph (circleWeight C) p).IsAcyclic

/-- Formal global bridge with a single geometric premise. -/
theorem not_approx_of_local_forest (hF : LocalFiveForest) : ¬Approx.ApproximateColorings := by
  intro h
  obtain ⟨c,w,hw⟩ : ∃ c w, Approx.Fractional w ∧ Repair.Repaired w c := by
    obtain ⟨w,hm,hb,hs,hz⟩ := Approx.exists_fractional h
    have hw : Approx.Fractional w := ⟨hm,hb,hs,hz⟩
    obtain ⟨c,hc⟩ := Repair.exists_repaired_of_fractional hw
    exact ⟨c,w,hw,hc⟩
  obtain ⟨hf,hc⟩ := hw
  have hb i : ∀ᵐ x ∂volume, w i x ∈ Icc 0 1 := .of_forall (hf.bounds i)
  obtain ⟨hm,hd,hi,hcov,-⟩ := Repair.palette_spec hf.measurable hb hf.simplex
    (Repair.component_zero_of_sum_zero hf.measurable hb hf.zero_defect)
  obtain ⟨p,-,hno⟩ := exists_cycle_of_independent hc.nullMeasurable hc.independent hm hc.extends_palette
  exact hno (hF _ hm hd hi hcov p)

#print axioms not_approx_of_local_forest
end HN
