import Submission.StarWindowSampleSuccess

/-! # Physical returned family frozen before any color choice -/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
open scoped BigOperators Classical
noncomputable section
namespace StarWindowPreprocess
open StarWindowAtom StarWindowAtom.Prepared StarWindowSource StarWindowColor StarWindowReturn
open StarWindowSample StarWindowCutoff
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {Ω P : Finset V} (D : ScaleData)
variable (Q : StarWindow.ScaledFullStarPreparation G Ω P D.h StarWindow.plannedRetuning)

/-- OUTPUT record. The original partition and returned physical paths are
constructed; there are no host connectors and no ambient cycle deletion. -/
structure Returned (z : V → Bool) where
  atoms : Atomization G (selectedSet z) (retainedCross G (selectedSet z) (exceptions G Q) (home G Q))
    (reservationRow G (selectedSet z) (exceptions G Q) (home G Q)) (spokeClass (exceptions G Q) (home G Q))
  size : ℕ
  family : Frozen atoms.partition (home G Q) (Fin size)
  geometry : Geometry G (anchors G Q) (selectedSet z) (exceptions G Q) (home G Q) atoms family
  fresh : family.Fresh
  normal_load : ∀ y ∈ anchors G Q, (family.returnedCount family.sharedList y : ℝ) ≤ D.Bret
  exceptional_load : ∀ y ∈ anchors G Q, (family.returnedCount family.exceptionalList y : ℝ) ≤ D.Bret
  original_coverage : ∀ e ∈ originalEdges G (selectedSet z),
    (∃ i, e ∈ (family.paths i).walk.edges) ↔
      e ∉ atoms.partition.omittedEdges (Assembly.omitted G (anchors G Q) (selectedSet z) (exceptions G Q) (home G Q) atoms)
  atom_range : ∀ a : atoms.partition.atoms,
    (∃ i, family.atom i = a) ↔ a ∈ Assembly.kept G (anchors G Q) (selectedSet z) (exceptions G Q) (home G Q) atoms

/-- Use the actual bounded-return producer, WITHOUT choosing any future color. -/
theorem exists_returned (T : Gates D) (hN : Ω.card = D.N) (hP : P ⊆ Ω)
    (hclosed : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω) (heven : PhysicalGraph.EvenGraph G)
    (z : V → Bool) (hz : 0 < (law (anchors G Q)).weight z) (hp : Passing G D Q z) [Nonempty V] :
    Nonempty (Returned G D Q z) := by
  have tests := originalTests G D Q T hN hP hclosed z hz hp
  have hSA := tests.selected_anchors
  obtain ⟨B⟩ := Prepared.exists_atomization G Q hP hclosed heven (selectedSet z) hSA
    (p := p) (s := D.s) (by norm_num [p]) (reservation_margin T) (by
      intro v hv
      have hs := tests.internal_scalar v
      have hd : oldDegree G Q v ≤ (internalRow G (home G Q) v).card := by
        unfold oldDegree
        apply Nat.cast_le.mpr
        apply Finset.card_le_card
        intro w hw
        obtain ⟨ha, hh⟩ := (mem_internalRow _ _ _ _).mp hw
        exact (mem_internalRow _ _ _ _).mpr ⟨ha.1,hh⟩
      have hm := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*p by positivity [p_pos])
      linarith)
  let fallback : V := Classical.choice inferInstance
  let hhost := fun v hv => tests.anchors_hosted v (hSA hv)
  obtain ⟨R,hgeom,hfresh,hNret,hXret⟩ := Assembly.exists_bounded_physical_run
    G (anchors G Q) (selectedSet z) (exceptions G Q) (home G Q) B hhost fallback
    tests.exceptions_disjoint hSA tests.anchors_hosted tests.p_nonneg tests.t_nonneg tests.s_nonneg
    tests.normal_source tests.exceptional_source tests.return_union_gate
  let F₀ := R.frozen tests.exceptions_disjoint hSA
  let F := F₀.enumerate
  refine ⟨{
    atoms := B
    size := Fintype.card (Assembly.kept G (anchors G Q) (selectedSet z) (exceptions G Q) (home G Q) B)
    family := F
    geometry := F₀.enumerate_geometry hgeom
    fresh := F₀.enumerate_fresh hfresh
    normal_load := ?_
    exceptional_load := ?_
    original_coverage := ?_
    atom_range := ?_ }⟩
  · intro y hy
    simpa only [F, F₀.enumerate_normalCount, ScaleData.Bret, StarWindowSource.Bret] using hNret y hy
  · intro y hy
    simpa only [F, F₀.enumerate_exceptionalCount, ScaleData.Bret, StarWindowSource.Bret] using hXret y hy
  · intro e he
    exact (F₀.reindex_edge_coverage (Fintype.equivFin _).symm e).trans
      (R.original_edge_coverage tests.exceptions_disjoint hSA e he)
  · intro a
    constructor
    · rintro ⟨i,hi⟩
      have hm := ((Fintype.equivFin _).symm i).property
      exact hi ▸ hm
    · intro ha
      let K := Assembly.kept G (anchors G Q) (selectedSet z) (exceptions G Q) (home G Q) B
      let e := Fintype.equivFin K
      refine ⟨e ⟨a,ha⟩, ?_⟩
      change (e.symm (e ⟨a,ha⟩)).val = a
      rw [Equiv.symm_apply_apply]

namespace Returned
variable {G D Q} {z : V → Bool} (C : Returned G D Q z)
def omitted : Finset C.atoms.partition.atoms :=
  Assembly.omitted G (anchors G Q) (selectedSet z) (exceptions G Q) (home G Q) C.atoms

def omissionBill : ℕ := C.atoms.partition.debt C.omitted

lemma omission_incidence :
    (∑ v ∈ selectedSet z, StarWindow.incidence (C.atoms.partition.omittedEdges C.omitted) v) =
      2 * C.omissionBill := C.atoms.partition.omission_incidence C.omitted

/-- Complete all-list endpoint tariff, with both actual returned systems. -/
theorem source_tariff (T : Gates D) (hN : Ω.card = D.N) (hP : P ⊆ Ω)
    (hclosed : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω)
    (hz : 0 < (law (anchors G Q)).weight z) (hp : Passing G D Q z)
    (i : Host G Q) (v : RefVertex G Q z i) :
    (C.family.endpointCount Finset.univ v.val.val : ℝ) / (reference G Q z i).degree v ≤ 5*p := by
  have tests := originalTests G D Q T hN hP hclosed z hz hp
  have hd := tests.reference_degrees i v.val.val (core_host G Q i v.val) (ref_not_selected G Q z i v)
  have hb := C.family.complete_endpoint_tariff C.geometry p_pos.le T.s_pos.le (Bret_nonneg T)
    T.d0_pos (h_pos T) (oldDegree G Q) (refDegree G Q z) tests.internal_scalar
    C.normal_load C.exceptional_load T.source_diet v.val.val hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1
  rwa [refDegree_eq G Q z i v] at hb

/-- Exact palette-law primitive tests for this frozen returned family. -/
theorem colorTests (T : Gates D) (hN : Ω.card = D.N) (hP : P ⊆ Ω)
    (hclosed : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω)
    (hz : 0 < (law (anchors G Q)).weight z) (hp : Passing G D Q z) :
    Tests (A := anchors G Q) C.family p D.t D.s D.Bret D.d0 D.h D.q
      (oldDegree G Q) (refDegree G Q z) := by
  have tests := originalTests G D Q T hN hP hclosed z hz hp
  exact {
    selected_anchors := tests.selected_anchors
    selected_hosted := fun v hv => tests.anchors_hosted v (tests.selected_anchors hv)
    p_nonneg := tests.p_nonneg
    p_small := tests.p_small
    s_nonneg := tests.s_nonneg
    t_nonneg := tests.t_nonneg
    load_nonneg := Bret_nonneg T
    d0_pos := tests.d0_pos
    h_pos := tests.h_pos
    q_pos := tests.q_pos
    t_order := tests.t_order
    external_exposure := tests.external_exposure
    internal_scalar := tests.internal_scalar
    external_scalar := tests.external_scalar
    normal_load := C.normal_load
    exceptional_load := C.exceptional_load
    reference_degrees := tests.reference_degrees
    source_gate := T.source_diet
    shared_gate := by simpa only [zpow_neg, zpow_ofNat, one_div] using T.shared_palette }
end Returned
end StarWindowPreprocess
