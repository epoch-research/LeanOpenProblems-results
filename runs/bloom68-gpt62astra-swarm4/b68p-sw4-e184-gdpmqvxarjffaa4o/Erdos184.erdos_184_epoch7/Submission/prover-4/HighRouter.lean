import Submission.RouterBatch
import Submission.RouterFoot
import Submission.RouterStep

/-! # A batch of fresh local paths in sampled cores -/

namespace EG.High
open Finset SimpleGraph Erdos184.Core

variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {F R : Finset V} {r t : ℕ}

/-- The finite request theorem with explicit simple-path witnesses.  Jobs may
share terminals, and their terminal pair may be stationary. -/
theorem routeBatch (s : Setup G F r) (cert : s.ReservoirCert R)
    (x y : I → V) (W : I → Finset V) (U : Finset (Sym2 V))
    (hr : 64 ≤ r) (hm : Fintype.card V ≤ r^1001) (ht : t ≤ 10) (hU : RouterState r t U)
    (hI : Fintype.card I ≤ r^1038)
    (hEnd : ∀ v, (univ.filter fun j ↦ x j = v ∨ y j = v).card ≤ r^680)
    (hW : ∀ j, (W j).card ≤ r^450) (hn : ∀ j, x j ∉ s.low)
    (hL : ∀ j, s.label (x j) = s.label (y j)) :
    ∃ p : (j : I) → G.Walk (x j) (y j),
      BatchRoutes r t (fun j ↦ s.label (x j) ∩ R) W U p :=
  routeBatch_of_available (stepAvailable_of_reservoir s cert x y W hr hm hW hn hL) hr ht hU hI hEnd

omit [Fintype V] in
/-- A walk transfers to the graph whose edges are its own list of edges,
including for a stationary request. -/
theorem reachable_route_fromEdgeSet {x y : V} (p : G.Walk x y) :
    (fromEdgeSet (p.edges.toFinset : Set (Sym2 V))).Reachable x y := by
  refine ⟨p.transfer _ ?_⟩
  intro e he
  rw [edgeSet_fromEdgeSet]
  exact ⟨List.mem_toFinset.mpr he, G.not_isDiag_of_mem_edgeSet (p.edges_subset_edgeSet he)⟩

/-- Finset edge-pool form of `routeBatch`, recording the footprint even when
unused portions of a local network will later be discarded. -/
theorem exists_router_edge_pools (s : Setup G F r) (cert : s.ReservoirCert R)
    (x y : I → V) (W : I → Finset V) (U : Finset (Sym2 V))
    (hr : 64 ≤ r) (hm : Fintype.card V ≤ r^1001) (ht : t ≤ 10) (hU : RouterState r t U)
    (hI : Fintype.card I ≤ r^1038)
    (hEnd : ∀ v, (univ.filter fun j ↦ x j = v ∨ y j = v).card ≤ r^680)
    (hW : ∀ j, (W j).card ≤ r^450) (hn : ∀ j, s.label (x j) ∈ s.parts)
    (hL : ∀ j, s.label (x j) = s.label (y j)) : ∃ A : I → Finset (Sym2 V),
      (∀ j, (fromEdgeSet (↑(A j) : Set (Sym2 V))).Reachable (x j) (y j)) ∧
      (∀ j, (↑(A j) : Set (Sym2 V)) ⊆ G.edgeSet) ∧
      (∀ j e, e ∈ A j → (Sym2.map s.label e).IsDiag ∧ (∃ z ∈ e, z ∈ R)) ∧
      (∀ j v, v ∈ (A j).biUnion Sym2.toFinset → v = x j ∨ v = y j ∨ v ∈ R \ W j) ∧
      (∀ j, Disjoint (A j) U) ∧ (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      RouterState r (t+1) (U ∪ univ.biUnion A) := by
  have hn' (j : I) : x j ∉ s.low := s.label_mem_iff.mp (hn j)
  obtain ⟨p, hp⟩ := routeBatch s cert x y W U hr hm ht hU hI hEnd hW hn' hL
  refine ⟨fun j ↦ (p j).edges.toFinset, fun j ↦ reachable_route_fromEdgeSet (p j),
    fun j _ he ↦ (p j).edges_subset_edgeSet (List.mem_toFinset.mp he), ?_, ?_,
    hp.route_disjoint, hp.pairwise_disjoint, hp.state⟩
  · intro j e he
    obtain ⟨a, ha, b, _, rfl, ha', hb'⟩ := hp.edge_form_in_core j s Subset.rfl (hn' j) (hL j) he
    exact ⟨by simp [ha', hb'], a, Sym2.mem_mk_left .., (mem_sdiff.mp ha).1⟩
  · intro j v hv
    obtain ⟨e, he, hv⟩ := mem_biUnion.mp hv
    have hh := hp.vertex_of_edge j he (Sym2.mem_toFinset.mp hv)
    simp only [mem_insert] at hh
    exact hh.imp id (Or.imp id (fun h ↦ mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp h).1).2, (mem_sdiff.mp h).2⟩))

end EG.High
