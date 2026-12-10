import Submission.StarWindowAtomGeometry
import Submission.StarWindowAtomIncidence

/-!
# Adapter from the constructed core preparation

Core names and the host map are constructed from the disjoint retained
supports. The final theorem consumes `FullStarPreparation` and literal scalar
sample rows, and constructs the original-star atomization. It does not ask for
a partition, matching, source law, or routing conclusion as a hypothesis.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowAtom
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The unique retained-core name, or `none` for an unhosted label. -/
def coreHome (C : Finset (Finset V)) (v : V) : Option C :=
  if h : ∃ U : C, v ∈ U.val then some (Classical.choose h) else none

lemma coreHome_eq_some {C : Finset (Finset V)}
    (hC : (↑C : Set (Finset V)).PairwiseDisjoint id) (v : V) (U : C) :
    coreHome C v = some U ↔ v ∈ U.val := by
  unfold coreHome
  split_ifs with h
  · constructor
    · intro he
      have he' := Option.some.inj he
      exact he' ▸ Classical.choose_spec h
    · intro hv
      congr 1
      apply Subtype.ext
      by_contra hne
      exact Finset.disjoint_left.mp (hC (Classical.choose h).property U.property hne)
        (Classical.choose_spec h) hv
  · constructor
    · intro he; cases he
    · intro hv; exact (h ⟨U, hv⟩).elim

lemma internalRow_coreHome (G : SimpleGraph V) {C : Finset (Finset V)}
    (hC : (↑C : Set (Finset V)).PairwiseDisjoint id) {U : C} {v : V} (hv : v ∈ U.val) :
    internalRow G (coreHome C) v = G.neighborFinset v ∩ U.val := by
  ext x
  rw [mem_internalRow, (coreHome_eq_some hC v U).mpr hv]
  simp [coreHome_eq_some hC]

lemma externalRow_coreHome (G : SimpleGraph V) {C : Finset (Finset V)}
    (hC : (↑C : Set (Finset V)).PairwiseDisjoint id) {U : C} {v : V} (hv : v ∈ U.val) :
    externalRow G (coreHome C) v = G.neighborFinset v \ U.val := by
  rw [externalRow, internalRow_coreHome G hC hv]
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_inter]
  tauto

namespace Prepared
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {Ω P : Finset V} {h d t q a F : ℝ}
variable (Q : StarWindow.FullStarPreparation G Ω P h d t q a F)

abbrev cores : Finset (Finset V) := StarWindow.retainedCores G P t Q.execution.cores
abbrev anchors : Finset V := StarWindow.anchors G P t (cores G Q)
abbrev exceptions : Finset V := StarWindow.exceptional G Ω P t q (cores G Q)
abbrev home : V → Option (cores G Q) := coreHome (cores G Q)

lemma cores_disjoint : (↑(cores G Q) : Set (Finset V)).PairwiseDisjoint id := by
  intro U hU W hW hne
  exact Q.execution.cores_disjoint
    (StarWindow.retainedCores_subset G P t _ hU) (StarWindow.retainedCores_subset G P t _ hW) hne

lemma anchor_hosted {v : V} (hv : v ∈ (anchors G Q)) : ∃ U : (cores G Q), (home G Q) v = some U := by
  obtain ⟨U, hU, hv⟩ := Finset.mem_biUnion.mp hv
  exact ⟨⟨U, hU⟩, (coreHome_eq_some (cores_disjoint G Q) v ⟨U, hU⟩).mpr
    (StarWindow.goodEligible_subset G P t U hv)⟩

lemma anchor_row_bounds (hP : P ⊆ Ω)
    (hclosed : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω) {v : V} (hv : v ∈ (anchors G Q)) :
    h - t ≤ ((internalRow G (home G Q) v).card : ℝ) ∧ ((externalRow G (home G Q) v).card : ℝ) ≤ t := by
  obtain ⟨U, hU, hv⟩ := Finset.mem_biUnion.mp hv
  have hv' := (StarWindow.mem_goodEligible G P t U v).mp hv
  have hb := Q.anchor_bounds U hU v hv
  have hi := internalRow_coreHome G (cores_disjoint G Q) (U := ⟨U, hU⟩) hv'.2.1
  have he := externalRow_coreHome G (cores_disjoint G Q) (U := ⟨U, hU⟩) hv'.2.1
  refine ⟨?_, ?_⟩
  · change h - t ≤ ((internalRow G (coreHome (cores G Q)) v).card : ℝ)
    rw [hi]
    have hn := StarWindow.fullStarGraph_neighbor_eligible G Ω P hP hclosed hv'.1
    have hbb := hb.2.1
    rw [StarWindow.degreeWithin, hn] at hbb
    convert hbb using 1 <;> congr!
  · change ((externalRow G (coreHome (cores G Q)) v).card : ℝ) ≤ t
    rw [he]
    convert hb.1 using 1 <;> simp only [StarWindow.externalDegree] <;> congr!

/-- From the ACTUAL prepared cores and a passing scalar sample, construct all
original atoms, with retained-cross-only or whole failed-cross deferral. -/
theorem exists_atomization (hP : P ⊆ Ω)
    (hclosed : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω)
    (heven : PhysicalGraph.EvenGraph G) (S : Finset V) (hS : S ⊆ (anchors G Q))
    {p s : ℝ} (hp : 0 ≤ 1 - 4 * p)
    (hgate : 0 < (1 - 4 * p) * (h - t) - 2 * s - t)
    (hscalar : ∀ v ∈ S, (selectedCount S (internalRow G (home G Q) v) : ℝ) ≤
      2 * p * (internalRow G (home G Q) v).card + s) [Nonempty V] :
    Nonempty (Atomization G S (retainedCross G S (exceptions G Q) (home G Q))
      (reservationRow G S (exceptions G Q) (home G Q)) (spokeClass (exceptions G Q) (home G Q))) := by
  apply exists_lsmw_atomization G S (exceptions G Q) (home G Q) heven
  · exact Q.exceptional_disjoint.mono_right hS
  · intro v hv
    have hb := (anchor_row_bounds G Q) hP hclosed (hS hv)
    exact internal_margin_of_scalar G S (home G Q) hp hgate v hb.1 (hscalar v hv) hb.2

end Prepared
end StarWindowAtom
