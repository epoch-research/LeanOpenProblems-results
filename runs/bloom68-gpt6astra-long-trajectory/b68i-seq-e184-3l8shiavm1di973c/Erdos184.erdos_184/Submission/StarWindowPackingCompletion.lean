import Submission.StarWindowPackingFirstStage

/-!
# Exact residual incidence and ONE completion of the entire ambient remainder

The first physical packing is executed only after its schedule exists. The
completion theorem is then applied once to the whole even ambient remainder,
not to planning cores or to one chosen connected component. Its cycles may
leave the closed planning support.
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
open SimpleGraph PhysicalGraph SelectiveScaffold StarWindowAtom StarWindowPreprocess
open StarWindowLocal StarWindowHost StarWindowCutoff StarWindowCompletion
open StarWindowExecution StarWindowExecution.Prepared
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {Ω P : Finset V} {D : ScaleData} {gates : Gates D}
variable {C : Candidate G Ω P D gates}

lemma omitted_edge_original {e : Sym2 V}
    (he : e ∈ C.originalAtoms.partition.omittedEdges (totalOmitted C)) : e ∈ G.edgeSet := by
  obtain ⟨a,_,hea⟩ := Finset.mem_biUnion.mp he
  exact a.val.edge_original (C.originalAtoms.partition.valid a.val a.property) hea

namespace FirstStage
variable (Q : FirstStage C)

/-- Literal row equality in the actual first-stage ambient remainder. -/
lemma remainder_row (v : V) (hv : v ∈ C.S) (w : V) :
    (remainder G Q.cycles).Adj v w ↔ s(v,w) ∈ C.originalAtoms.partition.omittedEdges (totalOmitted C) := by
  constructor
  · intro hr
    have he : s(v,w) ∈ originalEdges G C.S :=
      (mem_originalEdges G C.S _).mpr ⟨hr.1,v,hv,by simp⟩
    apply Classical.not_not.mp
    intro hn
    exact hr.2 ((Q.original _ he).mpr hn)
  · intro ho
    have ha : G.Adj v w := omitted_edge_original ho
    have he : s(v,w) ∈ originalEdges G C.S :=
      (mem_originalEdges G C.S _).mpr ⟨ha,v,hv,by simp⟩
    exact ⟨ha,fun hu => (Q.original _ he).mp hu ho⟩

/-- Exact 2*D_omit, including both selected incidences at each selected center
of a weight-two selected--selected atom. -/
lemma residual_incidence : (∑ v ∈ C.S, (remainder G Q.cycles).degree v) = 2 * omissionBill C :=
  C.originalAtoms.partition.remaining_selected_incidence (totalOmitted C) _ Q.remainder_row

lemma residual_incidence_real : (∑ v ∈ C.S, ((remainder G Q.cycles).degree v : ℝ)) = 2 * omissionBill C := by
  exact_mod_cast Q.residual_incidence
end FirstStage

/-- Append any partial packing of the ACTUAL remainder. The physical graph
embeddings, coverage and cross-family edge-disjointness are all proved. -/
theorem append_remainder_packing (A : Finset G.Subgraph)
    (hA : ∀ B ∈ A, IsCycle B.coe)
    (hAd : Set.PairwiseDisjoint (A : Set G.Subgraph) Subgraph.edgeSet)
    (E : Finset (remainder G A).Subgraph)
    (hE : ∀ B ∈ E, IsCycle B.coe)
    (hEd : Set.PairwiseDisjoint (E : Set (remainder G A).Subgraph) Subgraph.edgeSet)
    (S : Finset V)
    (hcover : ∀ v ∈ S, ∀ w, (remainder G A).Adj v w → ∃ B ∈ E, B.Adj v w) :
    ∃ F : Finset G.Subgraph,
      (∀ B ∈ F, IsCycle B.coe) ∧
      Set.PairwiseDisjoint (F : Set G.Subgraph) Subgraph.edgeSet ∧
      (∀ v ∈ S, ∀ w, G.Adj v w → ∃ B ∈ F, B.Adj v w) ∧
      F.card ≤ A.card + E.card := by
  let hRG := remainder_le A
  let L := liftFamily hRG E
  refine ⟨A ∪ L,?_,?_,?_,?_⟩
  · intro B hB
    rcases Finset.mem_union.mp hB with hB | hB
    · exact hA B hB
    · obtain ⟨B',hB',rfl⟩ := (mem_liftFamily hRG E B).mp hB
      exact hE B' hB'
  · rw [Finset.coe_union]
    apply hAd.union (pairwiseDisjoint_liftFamily hRG hEd)
    intro B hB K hK _
    obtain ⟨K',hK',rfl⟩ := (mem_liftFamily hRG E K).mp hK
    apply Set.disjoint_left.mpr
    intro e heB heK
    have her := K'.edgeSet_subset heK
    change e ∈ (G \ familyGraph A).edgeSet at her
    rw [edgeSet_sdiff,familyGraph_edgeSet] at her
    exact her.2 (Set.mem_iUnion₂.mpr ⟨B,hB,heB⟩)
  · intro v hv w hvw
    by_cases hu : (familyGraph A).Adj v w
    · obtain ⟨B,hB,hvw⟩ := hu
      exact ⟨B,Finset.mem_union_left _ hB,hvw⟩
    · obtain ⟨B,hB,hvw⟩ := hcover v hv w ⟨hvw,hu⟩
      exact ⟨liftSubgraph hRG B,Finset.mem_union_right _
        ((mem_liftFamily hRG E _).mpr ⟨B,hB,rfl⟩),hvw⟩
  · simpa only [L,card_liftFamily] using Finset.card_union_le A L

lemma qr_bill (C : Candidate G Ω P D gates) (hN : Ω.card = D.N) :
    (D.q : ℝ) * Fintype.card C.Hosts ≤ D.N := by
  have hr : (Fintype.card C.Hosts : ℝ) < 2 * (Ω.card : ℝ) / D.h := by
    simpa only [Fintype.card_coe] using C.preparation.core_count
  calc
    (D.q : ℝ) * Fintype.card C.Hosts ≤ D.q * (2 * (Ω.card : ℝ) / D.h) :=
      mul_le_mul_of_nonneg_left hr.le (Nat.cast_nonneg _)
    _ = (2 * (D.q : ℝ) / D.h) * D.N := by rw [hN]; ring
    _ ≤ 1 * (D.N : ℝ) := mul_le_mul_of_nonneg_right gates.qr_bill (Nat.cast_nonneg _)
    _ = _ := one_mul _

/-- The two physically executed phases have the audited strict total bill. -/
lemma total_bill (C : Candidate G Ω P D gates) (hN : Ω.card = D.N)
    {a b : ℕ} (ha : a ≤ 16 * D.N + D.q * Fintype.card C.Hosts)
    (hb : (b : ℝ) ≤ omissionBill C) : (a : ℝ) + b < 20 * D.N := by
  have ha' : (a : ℝ) ≤ 16 * D.N + D.q * Fintype.card C.Hosts := by exact_mod_cast ha
  have hd := omissionBill_bound C
  have hqr := qr_bill C hN
  calc
    (a : ℝ) + b ≤ (19 + 1602 * p) * D.N := by linarith
    _ < 20 * D.N := mul_lt_mul_of_pos_right (by norm_num [p]) gates.order_pos

/-- Complete candidate → genuine actual packing, with no schedule, kernel,
packing certificate, or final-disjointness assumption. Connectedness of the
AMBIENT graph is not used. -/
theorem candidate_packing (C : Candidate G Ω P D gates) (hN : Ω.card = D.N)
    (heven : EvenGraph G) :
    ∃ F : Finset G.Subgraph,
      (∀ B ∈ F, IsCycle B.coe) ∧
      Set.PairwiseDisjoint (F : Set G.Subgraph) Subgraph.edgeSet ∧
      (∀ v ∈ C.S, ∀ w, G.Adj v w → ∃ B ∈ F, B.Adj v w) ∧
      (F.card : ℝ) < 20 * D.N := by
  obtain ⟨Q⟩ := exists_firstStage C hN
  have heR := remainder_even heven Q.simple Q.disjoint
  -- ONE completion call, on the ENTIRE actual ambient remainder.
  obtain ⟨E,hE,hEd,hEc,hEb,_heFinal⟩ :=
    selected_incidence_completion_real (remainder G Q.cycles) heR C.S
  have hb : (E.card : ℝ) ≤ omissionBill C := by
    rw [Q.residual_incidence_real] at hEb
    linarith
  obtain ⟨F,hF,hFd,hFc,hFb⟩ := append_remainder_packing Q.cycles Q.simple Q.disjoint E hE hEd C.S hEc
  refine ⟨F,hF,hFd,hFc,?_⟩
  have hFb' : (F.card : ℝ) ≤ (Q.cycles.card : ℝ) + E.card := by exact_mod_cast hFb
  exact hFb'.trans_lt (total_bill C hN Q.count hb)
end StarWindowPacking
