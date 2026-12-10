import Submission.RoutingDefs
import Submission.ClosePathsBudget

/-! # Closing a batch of paths through routed returns -/

open SimpleGraph Finset

namespace EGSolve.Pool

variable {V : Type*}

section
variable {G : SimpleGraph V} {R : Finset V}

private lemma start_notMem_tail {x y : V} {p : G.Walk x y} (hp : p.IsPath) :
    x ∉ p.support.tail := by
  have h := hp.support_nodup
  rw [← p.cons_tail_support, List.nodup_cons] at h
  exact h.1

/-- Only the two ends may be common vertices. Separate the edges as well, to
rule out going out and back on a single physical edge. -/
private lemma append_return_isCycle {x y : V} {p : G.Walk x y} {q : G.Walk y x}
    (hp : p.IsPath) (hq : q.IsPath) (hne : x ≠ y)
    (meet : ∀ z ∈ p.support, z ∈ q.support → z = x ∨ z = y)
    (sep : Disjoint p.edgeSet q.edgeSet) : (p.append q).IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_append, ne_eq, Walk.eq_nil_iff_nil, Walk.nil_append_iff,
    Walk.tail_support_append, List.nodup_append']
  refine ⟨⟨hp.isTrail, hq.isTrail, fun _ he hf => Set.disjoint_left.mp sep he hf⟩,
    fun h => hne h.1.eq, hp.support_nodup.tail, hq.support_nodup.tail, ?_⟩
  intro z hzp hzq
  rcases meet z (List.mem_of_mem_tail hzp) (List.mem_of_mem_tail hzq) with rfl | rfl
  · exact start_notMem_tail hp hzp
  · exact start_notMem_tail hq hzq

/-- Every target misses `R` and every return edge touches `R`, so no return
edge can coincide with any target edge, even one from a different demand. -/
private lemma target_link_disjoint {x y a b : V} {p : G.Walk x y} {q : G.Walk a b}
    (avoid : ∀ z ∈ p.support, z ∉ R)
    (touch : ∀ ⦃v w⦄, q.toSubgraph.Adj v w → v ∈ R ∨ w ∈ R) :
    Disjoint p.edgeSet q.edgeSet := by
  apply Set.disjoint_left.mpr
  rintro ⟨v, w⟩ he hf
  have h := q.mem_edges_toSubgraph.mpr (show s(v, w) ∈ q.edges from hf)
  exact (touch (Subgraph.mem_edgeSet.mp h)).elim (avoid v (p.fst_mem_support_of_mem_edges he))
    (avoid w (p.snd_mem_support_of_mem_edges he))

private lemma closed_family [Fintype V] {F : SimpleGraph V} {m : ℕ} {x y : Fin m → V}
    (p : (i : Fin m) → G.Walk (x i) (y i)) (links : Links G F R y x)
    (hp : ∀ i, (p i).IsPath) (hne : ∀ i, x i ≠ y i)
    (avoid : ∀ i z, z ∈ (p i).support → z ∉ R)
    (sep : Pairwise fun i j => Disjoint (p i).edgeSet (p j).edgeSet) :
    (∀ i, ((p i).append (links.p i)).IsCycle) ∧
      Pairwise fun i j => Disjoint ((p i).append (links.p i)).edgeSet
        ((p j).append (links.p j)).edgeSet := by
  have mixed (i j : Fin m) : Disjoint (p i).edgeSet (links.p j).edgeSet :=
    target_link_disjoint (avoid i) (fun {_ _} h => links.touches (SimpleGraph.iSup_adj.mpr ⟨j, h⟩))
  constructor
  · intro i
    apply append_return_isCycle (hp i) (links.simple i) (hne i) _ (mixed i i)
    intro z hz hl
    rcases links.inside i z hl with h | h | hr
    · exact Or.inr h
    · exact Or.inl h
    · exact False.elim (avoid i z hz hr)
  · intro i j hij
    simp only [Walk.edgeSet_append, Set.disjoint_union_left, Set.disjoint_union_right]
    refine ⟨⟨sep hij, (mixed j i).symm⟩, mixed i j, Set.disjoint_left.mpr ?_⟩
    rintro ⟨v, w⟩ he hf
    exact links.separate hij ((links.p i).fst_mem_support_of_mem_edges he)
      ((links.p j).fst_mem_support_of_mem_edges hf)

end

variable [Fintype V] {G : SimpleGraph V} {R : Finset V} {P : Finset (Finset V)} {D cap : ℕ}

/-- Route a return from the far end of each target back to its source. The
return union is the only fault purchase; the full purchase has one cycle per
demand, hence price at most the batch size. -/
theorem canBuyPaths_of_canRoute (route : CanRoute G R P D cap) : CanBuyPaths G R P D cap := by
  classical
  intro m hm x y p hp hends hdisj F hF
  choose B hB hloc using fun i => (hp i).2.2
  have demands (i : Fin m) : y i ∉ R ∧ x i ∉ R ∧ y i ≠ x i ∧
      ∃ C ∈ P, y i ∈ C ∧ x i ∈ C := by
    obtain ⟨hxB, hxR⟩ := hloc i (x i) (p i).start_mem_support
    obtain ⟨hyB, hyR⟩ := hloc i (y i) (p i).end_mem_support
    exact ⟨hyR, hxR, (hp i).2.1.symm, B i, hB i, hyB, hxB⟩
  obtain ⟨links⟩ := route F hF m hm y x demands (by
    intro i j hij
    rw [Finset.pair_comm (y i) (x i), Finset.pair_comm (y j) (x j)]
    exact hends hij)
  let L := ⨆ i, (links.p i).toSubgraph.spanningCoe
  refine ⟨L, iSup_le (fun i => (links.p i).toSubgraph.spanningCoe_le),
    links.fresh, links.degree, links.touches, ?_⟩
  obtain ⟨hc, hd⟩ := closed_family p links (fun i => (hp i).1) (fun i => (hp i).2.1)
    (fun i z hz => (hloc i z hz).2) (by simpa only [Walk.edgeSet_toSubgraph] using hdisj)
  simpa only [L, Walk.toSubgraph_append, Subgraph.sup_spanningCoe, iSup_sup_eq] using
    budget_iSup_cycles (fun i => (p i).append (links.p i)) hc hd

end EGSolve.Pool
