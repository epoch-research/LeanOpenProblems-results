import Submission.E22Palm.OrdinaryCore
import Submission.Scratch7Core.OrdinaryConnected

/-! # From Palm thinning to one connected high-rate ordinary model

`OrdinaryModel.exists_connected_high_rate_model` takes only a lattice model. The new
sample is a base sample together with a representative of an actual component of the
thinned model. Its law is the component extension of the **conditioned** base law, not
in general an extension with the original base marginal. Selection keeps every incident
event name on each selected line, so neither of its two clock limits changes.
-/

open Set Filter MeasureTheory Relation Erdos101.ComponentSelection
open scoped Topology

namespace Erdos101.Ordinary29

variable {Ω : Type*} [MeasurableSpace Ω]

namespace Layout

variable (L : Layout Ω)

/-- Put the Palm half-open window in the event-set form used for component selection. -/
theorem hits_eq_eventSet (w : Ω) (i : ℕ) (a b : ℝ) :
    L.hits w i a b = {e | e ∈ L.event w ∧ i ∈ range (L.edge w e) ∧ (L.pos w e).1 ∈ Ico a b} := by
  ext e
  exact ⟨fun ⟨he, ht, s, hs⟩ => ⟨he, ⟨s, hs.symm⟩, ht⟩,
    fun ⟨he, ⟨s, hs⟩, ht⟩ => ⟨he, ht, s, hs.symm⟩⟩

/-- Literal equality of the sets of names, for arbitrary real endpoints (also negative times). -/
theorem selected_hits_eq (z : L.Selected) {i : ℕ} (hi : i ∈ L.selectedLayout.line z) (a b : ℝ) :
    L.selectedLayout.hits z i a b = L.hits z.val.1 i a b := by
  rw [L.selectedLayout.hits_eq_eventSet, L.hits_eq_eventSet]
  exact L.selectedLine_eventSet_eq z i hi {e | (L.pos z.val.1 e).1 ∈ Ico a b}

theorem selected_highRate_iff (z : L.Selected) {i : ℕ} (hi : i ∈ L.selectedLayout.line z) (c : ℝ) :
    L.selectedLayout.HighRate c z i ↔ L.HighRate c z.val.1 i := by
  simp only [HighRate, L.selected_hits_eq z hi]

/-- Non-vacuous connectivity in the sample's own graph of true events on live subtype IDs. -/
structure ConnectedAt (w : Ω) : Prop where
  line_nonempty : (L.line w).Nonempty
  event_nonempty : (L.event w).Nonempty
  joined (a b : L.line w) : TransGen (fun i j : L.line w => ∃ e : L.event w,
    i ∈ range ((L.sample w).edge e) ∧ j ∈ range ((L.sample w).edge e)) a b

theorem selected_connectedAt (z : L.Selected) : L.selectedLayout.ConnectedAt z := by
  have hi : z.val.2 ∈ L.selectedLayout.line z := L.graph.rep_mem_component z
  have h := L.connected_selected z hi hi
  obtain ⟨e, he, _⟩ := (Connectivity.rowGraph_active L.selectedLayout.hevent L.selectedLayout.hedge
    z z.val.2).mp h
  exact ⟨⟨_, hi⟩, ⟨e, he⟩, L.connected_sample z⟩

end Layout

namespace OrdinaryModel

variable [StandardBorelSpace Ω] [AddAction Site Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The limiting rate may equal `c`. Use the strictly smaller `c/2` only to obtain
finite component fibers; the output will retain the original lower bound `c`. -/
theorem finiteComponents_of_highRate (D : OrdinaryModel lattice μ) {c : ℝ} (hc : 0 < c)
    (hr : ∀ᵐ w ∂μ, ∀ i ∈ D.layout.line w, D.layout.HighRate c w i) : D.FiniteComponents := by
  apply D.ae_finite_reps_of_Ico (0, 1) (by simp [lattice]) (half_pos hc)
  intro i
  filter_upwards [hr] with w hw hi
  obtain ⟨_, r, hcr, hf, _⟩ := hw i hi
  filter_upwards [hf.eventually_const_lt ((half_lt_self hc).trans_le hcr),
    eventually_gt_atTop (0 : ℕ)] with n hn hn0
  rw [← D.layout.hits_eq_eventSet]
  exact ((lt_div_iff₀ (Nat.cast_pos.mpr hn0 : (0 : ℝ) < n)).mp hn).le

/-- Joint a.e. statement on the selected law. In particular the exceptional set need
not be sampled again for each line, window, or sign of time. -/
theorem componentLaw_ae_highRate (D : OrdinaryModel lattice μ) {c : ℝ}
    (hr : ∀ᵐ w ∂μ, ∀ i ∈ D.layout.line w, D.layout.HighRate c w i) :
    ∀ᵐ z ∂D.componentLaw, ∀ i ∈ D.layout.selectedLayout.line z, D.layout.selectedLayout.HighRate c z i := by
  filter_upwards [D.componentLaw_ae_base hr] with z hz i hi
  exact (D.layout.selected_highRate_iff z hi c).mpr (hz i (D.layout.selectedLine_live hi))

/-- No inputs besides `O`. The type of `N` pins its sample, action and probability law;
`N.positive_cell` is strict positive retained intensity and `K.pos` is the positive uniform
rate threshold. The equality to `componentModel` also identifies the name permutations.
Connectivity is pointwise, not only almost sure. No ergodicity is asserted. -/
theorem exists_connected_high_rate_model (O : OrdinaryModel lattice μ) :
    ∃ K : O.frame.Thinning O.frame.unitMarks,
      let D := O.thinned K
      ∃ hfin : D.FiniteComponents,
        letI := D.componentAction
        letI := D.isProbabilityComponentLaw hfin
        ∃ N : OrdinaryModel lattice D.componentLaw,
          N = D.componentModel hfin ∧ N.layout = D.layout.selectedLayout ∧
          (∀ z, N.layout.ConnectedAt z) ∧
          ∀ᵐ z ∂D.componentLaw, ∀ i ∈ N.layout.line z, N.layout.HighRate K.c z i := by
  obtain ⟨K, _, hr⟩ := O.exists_high_rate_model
  let D := O.thinned K
  have hfin := D.finiteComponents_of_highRate K.pos hr
  exact ⟨K, hfin, D.componentModel hfin, rfl, rfl, D.layout.selected_connectedAt,
    D.componentLaw_ae_highRate hr⟩

end OrdinaryModel
end Erdos101.Ordinary29
