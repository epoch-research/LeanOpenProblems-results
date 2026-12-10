import Submission.StarWindowHostExtraction

/-!
# Exact degrees of positive physical path systems

This is the deterministic connector maximum-degree-two certificate. It also
identifies the terminal set of the actual outside forest with its leaves.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph PhysicalEdgeExpansion PhysicalPathCover StarWindowHost
open scoped BigOperators Classical
noncomputable section
namespace StarWindowLocal
variable {V I : Type*} [Fintype V] {G : SimpleGraph V}

namespace PositivePath
variable (p : PositivePath G)
lemma degree_internal {v : V} (hv : v ∈ p.walk.support) (hfirst : v ≠ p.first) (hlast : v ≠ p.last) :
    p.walk.toSubgraph.spanningCoe.degree v = 2 := by
  rw [Subgraph.degree_spanningCoe, Subgraph.degree, Set.fintypeCard_eq_ncard]
  obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  have hi0 : i ≠ 0 := by
    intro h; subst i; exact hfirst (by simpa using hi.symm)
  have hil' : i < p.walk.length := by
    apply lt_of_le_of_ne hil
    intro h
    exact hlast (by simpa only [h, Walk.getVert_length] using hi.symm)
  rw [← hi]
  exact p.simple.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hil'

lemma degree_first : p.walk.toSubgraph.spanningCoe.degree p.first = 1 := by
  rw [Subgraph.degree_spanningCoe, Subgraph.degree, Set.fintypeCard_eq_ncard,
    p.simple.neighborSet_toSubgraph_startpoint p.not_nil, Set.ncard_singleton]
lemma degree_last : p.walk.toSubgraph.spanningCoe.degree p.last = 1 := by
  rw [Subgraph.degree_spanningCoe, Subgraph.degree, Set.fintypeCard_eq_ncard,
    p.simple.neighborSet_toSubgraph_endpoint p.not_nil, Set.ncard_singleton]

lemma degree_exact (v : V) : p.walk.toSubgraph.spanningCoe.degree v =
    if v = p.first ∨ v = p.last then 1 else if v ∈ p.walk.support then 2 else 0 := by
  by_cases hf : v = p.first
  · subst v; simp [p.degree_first]
  by_cases hl : v = p.last
  · subst v; simp [p.degree_last]
  by_cases hv : v ∈ p.walk.support
  · simp only [hf, hl, or_self, if_false, hv, if_true]
    exact p.degree_internal hv hf hl
  · simp only [hf, hl, or_self, if_false, hv]
    rw [Subgraph.degree_spanningCoe]
    exact Subgraph.degree_of_notMem_verts (by simpa using hv)
end PositivePath

namespace PathSystem
variable (P : PathSystem G I)

/-- Only the physical path edges are present, not arbitrary ambient chords. -/
def graph : SimpleGraph V where
  Adj v w := ∃ i, (P.path i).walk.toSubgraph.Adj v w
  symm := ⟨by rintro v w ⟨i, h⟩; exact ⟨i, h.symm⟩⟩
  loopless := ⟨by rintro v ⟨i, h⟩; exact ((P.path i).walk.toSubgraph.adj_sub h).ne rfl⟩

lemma graph_le : P.graph ≤ G := by
  rintro v w ⟨i, h⟩
  exact (P.path i).walk.toSubgraph.adj_sub h

lemma graph_edges (e : Sym2 V) : e ∈ P.graph.edgeSet ↔ ∃ i, e ∈ (P.path i).walk.edges := by
  induction e using Sym2.ind with | _ v w =>
    change (∃ i, (P.path i).walk.toSubgraph.Adj v w) ↔ _
    simp only [Walk.adj_toSubgraph_iff_mem_edges]

lemma neighbor_eq (i : I) {v : V} (hv : v ∈ (P.path i).walk.support) :
    P.graph.neighborSet v = (P.path i).walk.toSubgraph.neighborSet v := by
  ext w
  constructor
  · rintro ⟨j, hj⟩
    have he : i = j := by
      by_contra hn
      exact P.disjoint hn hv ((P.path j).walk.mem_verts_toSubgraph.mp ((P.path j).walk.toSubgraph.edge_vert hj))
    subst j
    exact hj
  · exact fun h => ⟨i, h⟩

lemma degree_at (i : I) {v : V} (hv : v ∈ (P.path i).walk.support) :
    P.graph.degree v = (P.path i).walk.toSubgraph.spanningCoe.degree v := by
  rw [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard, P.neighbor_eq i hv,
    Subgraph.degree_spanningCoe, Subgraph.degree, Set.fintypeCard_eq_ncard]

lemma degree_off {v : V} (hv : ¬∃ i, v ∈ (P.path i).walk.support) : P.graph.degree v = 0 := by
  apply (SimpleGraph.degree_eq_zero _ _).mpr
  rintro w ⟨i, hi⟩
  exact hv ⟨i, (P.path i).walk.mem_verts_toSubgraph.mp ((P.path i).walk.toSubgraph.edge_vert hi)⟩

/-- A complete connector graph has maximum degree two, outcome by outcome. -/
theorem degree_le_two (v : V) : P.graph.degree v ≤ 2 := by
  by_cases hv : ∃ i, v ∈ (P.path i).walk.support
  · obtain ⟨i, hi⟩ := hv
    rw [P.degree_at i hi, (P.path i).degree_exact]
    split_ifs <;> omega
  · rw [P.degree_off hv]; exact Nat.zero_le _

lemma degree_endpoint (i : I) (b : Bool) : P.graph.degree (P.endpoint i b) = 1 := by
  rw [P.degree_at i (P.endpoint_mem i b)]
  cases b
  · exact (P.path i).degree_first
  · exact (P.path i).degree_last

lemma degree_one_iff (v : V) : P.graph.degree v = 1 ↔ ∃ i b, P.endpoint i b = v := by
  constructor
  · intro hd
    have hv : ∃ i, v ∈ (P.path i).walk.support := by
      by_contra hn
      rw [P.degree_off hn] at hd
      contradiction
    obtain ⟨i, hi⟩ := hv
    rw [P.degree_at i hi, (P.path i).degree_exact] at hd
    by_cases he : v = (P.path i).first ∨ v = (P.path i).last
    · rcases he with h | h
      · exact ⟨i, false, h.symm⟩
      · exact ⟨i, true, h.symm⟩
    · simp [he, hi] at hd
  · rintro ⟨i, b, rfl⟩; exact P.degree_endpoint i b

lemma degree_pos_iff (v : V) : 0 < P.graph.degree v ↔ ∃ i, v ∈ (P.path i).walk.support := by
  constructor
  · intro hd
    by_contra h
    rw [P.degree_off h] at hd
    exact Nat.not_lt_zero _ hd
  · rintro ⟨i, hi⟩
    rw [P.degree_at i hi, (P.path i).degree_exact]
    split_ifs <;> omega

/-- A path system cannot contain a connector-only cycle. -/
theorem graph_acyclic : P.graph.IsAcyclic := by
  intro v p hp
  obtain ⟨i, hi⟩ := p.adj_snd hp.not_nil
  let q := (P.path i).walk.transfer P.graph (fun e he => (P.graph_edges e).mpr ⟨i, he⟩)
  have hv : v ∈ q.support := by
    rw [Walk.support_transfer]
    exact (P.path i).walk.mem_verts_toSubgraph.mp ((P.path i).walk.toSubgraph.edge_vert hi)
  have hr : P.graph.Reachable v (P.path i).first := (q.takeUntil v hv).reachable.symm
  have hadj : P.graph.Adj (P.path i).first q.snd := q.adj_snd
    (Walk.not_nil_of_ne (P.path i).distinct)
  have hpath := (StarWindowHost.cycle_component p hp P.degree_le_two _ _).mpr ⟨hadj, hr⟩
  have hmem := p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hpath)
  have hn := hp.ncard_neighborSet_toSubgraph_eq_two hmem
  have hle := Set.ncard_le_ncard (p.toSubgraph.neighborSet_subset (P.path i).first)
  have hdeg : (P.graph.neighborSet (P.path i).first).ncard = 1 := by
    rw [← Set.fintypeCard_eq_ncard, card_neighborSet_eq_degree]
    exact P.degree_endpoint i false
  omega
end PathSystem
end StarWindowLocal

namespace StarWindowHost
variable {V : Type*} [Fintype V] {G H : SimpleGraph V}

/-- The extracted outside paths have EXACTLY the degree-one vertices as
endpoints. Thus a geometric terminal degree test supplies the local matching. -/
theorem forestSystem_endpoints (hHG : H ≤ G) (hf : H.IsAcyclic) (hd : ∀ v, H.degree v ≤ 2) (v : V) :
    (∃ c b, (forestSystem hHG hf hd).endpoint c b = v) ↔ H.degree v = 1 := by
  have hgraph : (forestSystem hHG hf hd).graph = H := by
    apply SimpleGraph.edgeSet_injective
    ext e
    exact ((forestSystem hHG hf hd).graph_edges e).trans (forestSystem_edges hHG hf hd e)
  rw [← (forestSystem hHG hf hd).degree_one_iff, hgraph]

namespace CycleFamily
variable (F : CycleFamily G) (released : Set (Sym2 V))
lemma extract_endpoints (v : V) :
    (∃ i b, (F.extract released).paths.endpoint i b = v) ↔ (F.residual released).degree v = 1 :=
  forestSystem_endpoints _ _ _ v
end CycleFamily
end StarWindowHost
