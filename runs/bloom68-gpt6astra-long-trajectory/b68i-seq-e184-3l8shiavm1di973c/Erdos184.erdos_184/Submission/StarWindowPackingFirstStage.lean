import Submission.StarWindowScheduleExecution

/-!
# The first ACTUAL physical packing and exact original-star omission ledger

No ambient cycle is deleted until the whole schedule has been constructed.
Fresh returns and reference connectors never enter the original selected-star
ownership ledger. Whole atoms, including weight-two selected--selected atoms,
remain the units of omission and debt.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowPacking
open SimpleGraph PhysicalGraph StarWindowAtom StarWindowPreprocess StarWindowLocal StarWindowHost
open StarWindowRouting StarWindowSweep StarWindowCutoff StarWindowColor StarWindowSchedule
open StarWindowExecution StarWindowExecution.Prepared
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {Ω P : Finset V} {D : ScaleData} {gates : Gates D}
variable (C : Candidate G Ω P D gates)

def totalOmitted : Finset C.originalAtoms.partition.atoms :=
  C.returned.omitted ∪ (parity C).omitted.image C.returned.family.atom

def omissionBill : ℕ := C.originalAtoms.partition.debt (totalOmitted C)

lemma returned_not_omitted (j : AtomIndex C) : C.returned.family.atom j ∉ C.returned.omitted := by
  have hk := (C.returned.atom_range (C.returned.family.atom j)).mp ⟨j,rfl⟩
  simp only [StarWindowPreprocess.Returned.omitted,StarWindowReturn.Assembly.omitted,
    Finset.mem_sdiff,Finset.mem_univ,true_and,not_not]
  exact hk

lemma omission_classes_disjoint : Disjoint C.returned.omitted
    ((parity C).omitted.image C.returned.family.atom) := by
  apply Finset.disjoint_left.mpr
  intro a ha hp
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
  exact returned_not_omitted C j ha

lemma parity_bill_exact : C.originalAtoms.partition.debt ((parity C).omitted.image C.returned.family.atom) =
    ∑ j ∈ (parity C).omitted, tau C j := by
  unfold Partition.debt
  exact Finset.sum_image (fun _ _ _ _ he => C.returned.family.injective he)

/-- Disjoint original omission classes make the final debt an exact sum. -/
lemma omissionBill_exact : omissionBill C = C.returned.omissionBill + ∑ j ∈ (parity C).omitted, tau C j := by
  rw [omissionBill,totalOmitted,Partition.debt,Finset.sum_union (omission_classes_disjoint C)]
  rw [← parity_bill_exact C]
  rfl

lemma omissionBill_bound : (omissionBill C : ℝ) ≤ 1602 * p * D.N + 2 * D.q * Fintype.card C.Hosts := by
  have hp := (parity C).omission_debt
  have hp' : (∑ j ∈ (parity C).omitted, tau C j : ℕ) ≤ 2 * D.q * Fintype.card C.Hosts := hp
  rw [omissionBill_exact,Nat.cast_add]
  have hpR : ((∑ j ∈ (parity C).omitted, tau C j : ℕ) : ℝ) ≤ 2 * D.q * Fintype.card C.Hosts := by exact_mod_cast hp'
  exact add_le_add C.omission_bill hpR

lemma owner_unique {e : Sym2 V} {a b : C.originalAtoms.partition.atoms}
    (ha : e ∈ a.val.edges) (hb : e ∈ b.val.edges) : a = b := by
  apply Subtype.ext
  by_contra hab
  exact Finset.disjoint_left.mp (C.originalAtoms.partition.disjoint a.property b.property hab) ha hb

/-- Exact ORIGINAL edge coverage after the additional whole-atom parity
omissions. No selected--selected atom is split into cheaper half-atoms. -/
lemma retained_original (e : Sym2 V) (he : e ∈ originalEdges G C.S) :
    (∃ j ∈ kept C, e ∈ (C.paths j).walk.edges) ↔
      e ∉ C.originalAtoms.partition.omittedEdges (totalOmitted C) := by
  constructor
  · rintro ⟨j,hj,hej⟩ hbad
    obtain ⟨a,ha,hea⟩ := Finset.mem_biUnion.mp hbad
    rcases Finset.mem_union.mp ha with ha | ha
    · exact ((C.original_coverage e he).mp ⟨j,hej⟩)
        (Finset.mem_biUnion.mpr ⟨a,ha,hea⟩)
    · obtain ⟨k,hk,hka⟩ := Finset.mem_image.mp ha
      have hej' := (C.returned.family.original_ownership e he j).mp hej
      have hea' : e ∈ (C.returned.family.atom k).val.edges := hka.symm ▸ hea
      have hkj := C.returned.family.injective (owner_unique C hea' hej')
      exact (Finset.mem_sdiff.mp hj).2 (hkj ▸ hk)
  · intro hn
    have hpre : e ∉ C.originalAtoms.partition.omittedEdges C.returned.omitted := by
      intro hp
      obtain ⟨a,ha,hea⟩ := Finset.mem_biUnion.mp hp
      exact hn (Finset.mem_biUnion.mpr ⟨a,Finset.mem_union_left _ ha,hea⟩)
    obtain ⟨j,hj⟩ := (C.original_coverage e he).mpr hpre
    refine ⟨j,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩,hj⟩
    intro hpar
    exact hn (Finset.mem_biUnion.mpr ⟨C.returned.family.atom j,
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,hpar,rfl⟩),
      (C.returned.family.original_ownership e he j).mp hj⟩)

/-- The invariant is literal even before finalization. All connector edges
avoid every selected label, independently of cross-color tentative collisions. -/
lemma configuration_original (A : Configuration C) (e : Sym2 V) (he : e ∈ originalEdges G C.S) :
    (∃ c, (A.color c).family.Used e) ↔ ∃ j ∈ kept C, e ∈ (C.paths j).walk.edges := by
  constructor
  · rintro ⟨c,hc⟩
    rcases (A.exact_edges c e).mp hc with hm | ⟨i,hi⟩
    · obtain ⟨j,hj⟩ := ((paths C c).graph_edges e).mp hm
      exact ⟨j.val,j.property.1,hj⟩
    · obtain ⟨_,v,hv,hve⟩ := (mem_originalEdges G C.S e).mp he
      exact (reference_unselected C i (Subgraph.mem_verts_of_mem_edge (A.connectors.inside i c hi) hve) hv).elim
  · rintro ⟨j,hj,he⟩
    let k : ColorIndex C (C.color j) := ⟨j,hj,rfl⟩
    exact ⟨C.color j,(A.color (C.color j)).material_used k he⟩

/-- Output certificate of the EXECUTED first packing. Its constructor below
uses actual initialized states, actual kernels and a built physical schedule. -/
structure FirstStage where
  cycles : Finset G.Subgraph
  simple : ∀ B ∈ cycles, IsCycle B.coe
  disjoint : Set.PairwiseDisjoint (cycles : Set G.Subgraph) Subgraph.edgeSet
  count : cycles.card ≤ 16 * D.N + D.q * Fintype.card C.Hosts
  original : ∀ e ∈ originalEdges G C.S,
    (∃ B ∈ cycles, e ∈ B.edgeSet) ↔ e ∉ C.originalAtoms.partition.omittedEdges (totalOmitted C)

/-- The first-stage cycle bill is 16*sum m_i + q*r, not Q*r. This is the
first actual physical packing, AFTER all planning and geometric choices. -/
theorem exists_firstStage (hN : Ω.card = D.N) : Nonempty (FirstStage C) := by
  obtain ⟨A,hstart⟩ := exists_initialized_configuration C hN
  let schedule := StarWindowSchedule.GeometricSchedule.build hN A (allHosts C)
  let F : Colors C → CycleFamily G := fun c => (schedule.final.color c).family
  have hcross : ∀ c d, c ≠ d → ∀ e, (F c).Used e → (F d).Used e → False := by
    intro c d hcd e hc hd
    exact StarWindowSchedule.final_colors_disjoint schedule (mem_allHosts C) hcd hc hd
  obtain ⟨hsimple,hdis,hcount,hedges⟩ := physical_palette_packing (m C) D.q F hcross
    (fun i c => schedule.final_private_count i c (hstart _) (mem_allHosts C))
    (fun c => schedule.final_count_le_hosts (.inr c) (hstart _) (mem_allHosts C))
  refine ⟨⟨packing F,hsimple,hdis,?_,?_⟩⟩
  · apply hcount.trans
    have hm : (∑ i : C.Hosts, m C i) ≤ D.N := (host_sum G C.preparation).trans_eq hN
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 16 hm) _
  · intro e he
    exact (hedges e).trans ((configuration_original C schedule.final e he).trans (retained_original C e he))
end StarWindowPacking
