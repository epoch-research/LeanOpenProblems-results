import FormalConjecturesUtil
import Submission.Rates

/-!
# Erdős Problem 74

*Reference:* [erdosproblems.com/74](https://www.erdosproblems.com/74)
-/

open Filter SimpleGraph

open scoped Topology Real

namespace Erdos74

open Erdos74

universe u
variable {V : Type u}

/--
For a given subgraph `A`, this is the set of all numbers `k` such that `A` can be made
bipartite by deleting `k` edges.
-/
def SimpleGraph.edgeDistancesToBipartite {G : SimpleGraph V} (A : G.Subgraph) : Set ℕ :=
  { (E.ncard) | (E : Set (Sym2 V)) (_ : E ⊆ A.edgeSet) (_ : IsBipartite (A.deleteEdges E).coe)}

/--
The minimum number of edges that must be deleted from a subgraph `A` to make it bipartite.
-/
noncomputable def SimpleGraph.minEdgeDistToBipartite {G : SimpleGraph V} (A : G.Subgraph) : ℕ :=
  sInf <| SimpleGraph.edgeDistancesToBipartite A

/--
For a graph `G` and a number `n`, this is the set of `minEdgeDistToBipartite A` for all
induced subgraphs `A` of `G` on `n` vertices.
-/
def SimpleGraph.subgraphEdgeDistsToBipartite (G : SimpleGraph V) (n : ℕ) : Set ℕ :=
  { (SimpleGraph.minEdgeDistToBipartite A) |
    (A : Subgraph G) (_ : A.verts.ncard = n) (_ : A.verts.Finite) }

/--
For a given graph $G$ and size $n$, this defines the smallest number $k$
such that any subgraph of $G$ on $n$ vertices can be made bipartite by deleting
at most $k$ edges.

This value is optimal because it is the maximum of `minEdgeDistToBipartite` taken
over all $n$-vertex subgraphs. This means there exists at least one $n$-vertex
subgraph that requires exactly this many edge deletions.
This is Definition 3.1 in [EHS82].

[EHS82] Erdős, P. and Hajnal, A. and Szemerédi, E.,
  *On almost bipartite large chromatic graphs* Theory and practice of combinatorics (1982), 117-123.
-/
noncomputable def SimpleGraph.maxSubgraphEdgeDistToBipartite
    (G : SimpleGraph V) (n : ℕ) : ℕ := sSup <| SimpleGraph.subgraphEdgeDistsToBipartite G n

/--
Let $f(n)\to \infty$ possibly very slowly.
Is there a graph of infinite chromatic number such that every finite subgraph on $n$
vertices can be made bipartite by deleting at most $f(n)$ edges?
-/
theorem erdos_74 : ∀ f : ℕ → ℕ, Tendsto f atTop atTop →
    (∃ (V : Type u) (G : SimpleGraph V), G.chromaticNumber = ⊤ ∧
    ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) := by
  sorry

-- TODO(firsching): add the remaining statements/comments

/-- The full edge set is always a candidate for bipartizing deletions. -/
private theorem totalEdgesCandidate {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, fun _ h => h, ⟨Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩, rfl⟩
  intro v w ha
  exact False.elim (ha.2 ha.1)

private theorem boundEdgeNcard {G : SimpleGraph V} (A : G.Subgraph) (ha : A.verts.Finite) :
    A.edgeSet.Finite ∧ A.edgeSet.ncard ≤ A.verts.ncard * A.verts.ncard := by
  let f : V × V → Sym2 V := fun p => s(p.1,p.2)
  have sub : A.edgeSet ⊆ f '' (A.verts ×ˢ A.verts) := by
    intro e
    induction e using Sym2.ind with
    | h v w =>
      intro he
      have h : A.Adj v w := he
      exact ⟨(v,w), ⟨A.edge_vert h, A.edge_vert h.symm⟩, rfl⟩
  have fin := (ha.prod ha).image f
  refine ⟨fin.subset sub, (Set.ncard_le_ncard sub fin).trans ?_⟩
  rw [← Set.ncard_prod]
  exact Set.ncard_image_le (ha.prod ha)

private theorem localFromMax {G : SimpleGraph V} (f : ℕ → ℕ)
    (h : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) (S : Finset V) :
    FewOn G (S : Set V) (f S.card) := by
  classical
  let A := (⊤ : G.Subgraph).induce (S : Set V)
  have hnum : A.verts.ncard = S.card := Set.ncard_coe_finset S
  have hfin : A.verts.Finite := S.finite_toSet
  have hsmem : SimpleGraph.minEdgeDistToBipartite A ∈ G.subgraphEdgeDistsToBipartite S.card :=
    ⟨A, hnum, hfin, rfl⟩
  have bdd : BddAbove (G.subgraphEdgeDistsToBipartite S.card) := by
    refine ⟨S.card*S.card, ?_⟩
    rintro n ⟨T, hT, hTf, rfl⟩
    have htot := csInf_le (OrderBot.bddBelow _) (totalEdgesCandidate T)
    exact htot.trans (hT ▸ (boundEdgeNcard T hTf).2)
  have hmin : SimpleGraph.minEdgeDistToBipartite A ≤ f S.card :=
    (le_csSup bdd hsmem).trans (h _)
  obtain ⟨E, hsub, ⟨col⟩, heq⟩ := csInf_mem (s := SimpleGraph.edgeDistancesToBipartite A)
    ⟨_, totalEdgesCandidate A⟩
  have hE := (boundEdgeNcard A hfin).1.subset hsub
  let c (v : V) : Bool := if hv : v ∈ S then finTwoEquiv (col ⟨v, hv⟩) else false
  refine ⟨c, hE.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hE, heq]
    exact hmin
  · intro v w hv hw hadj hEq
    apply hE.mem_toFinset.mpr
    by_contra he
    have hc := col.valid (v := ⟨v,hv⟩) (w := ⟨w,hw⟩) (show (A.deleteEdges E).Adj v w from
      ⟨⟨hv,hw,hadj⟩, he⟩)
    change v ∈ S at hv
    change w ∈ S at hw
    exact hc (finTwoEquiv.injective (by simpa only [c, dif_pos hv, dif_pos hw] using hEq))

end Erdos74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨f, hf, hbad⟩ := Erdos74.counter_rate
  obtain ⟨V, G, hG, hloc⟩ := h f hf
  exact hbad G (Erdos74.localFromMax f hloc) hG
