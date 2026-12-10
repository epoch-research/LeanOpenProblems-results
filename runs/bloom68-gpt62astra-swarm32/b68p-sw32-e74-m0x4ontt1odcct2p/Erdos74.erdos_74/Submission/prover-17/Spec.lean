import FormalConjecturesUtil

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

namespace Disproof
variable {G : _root_.SimpleGraph V}
private theorem allEdgesMem (A : G.Subgraph) :
    A.edgeSet.ncard ∈ G.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ?_, rfl⟩
  exact ⟨fun _ => 0, fun h => (h.2 h.1).elim⟩
private theorem edgeSet_sub_sym2 (A : G.Subgraph) (hv : A.verts.Finite) :
    A.edgeSet ⊆ (hv.toFinset.sym2 : Set (Sym2 V)) := by
  intro e he
  induction e using Sym2.ind with
  | h a b =>
    have h : A.Adj a b := he
    exact Finset.mk_mem_sym2_iff.mpr ⟨hv.mem_toFinset.mpr h.fst_mem, hv.mem_toFinset.mpr h.snd_mem⟩
private theorem bdd_dists (n : ℕ) : BddAbove (G.subgraphEdgeDistsToBipartite n) := by
  refine ⟨(n + 1).choose 2, ?_⟩
  rintro _ ⟨A, hA, hAf, rfl⟩
  refine (Nat.sInf_le (allEdgesMem A)).trans ?_
  have h := Set.ncard_le_ncard (edgeSet_sub_sym2 A hAf) (Finset.finite_toSet _)
  rwa [Set.ncard_coe_finset, Finset.card_sym2, ← Set.ncard_eq_toFinset_card A.verts hAf, hA] at h

theorem localCutInduce {f : ℕ → ℕ} (h : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n)
    (S : Finset V) : ∃ E : Finset (Sym2 V), E.card ≤ f S.card ∧
        ((G.deleteEdges ↑E).induce ↑S).IsBipartite := by
  classical
  let A : G.Subgraph := _root_.SimpleGraph.Subgraph.induce ⊤ ↑S
  have ha : A.verts = (S : Set V) := rfl
  have hav : A.verts.Finite := ha ▸ S.finite_toSet
  have hm : G.minEdgeDistToBipartite A ∈ G.subgraphEdgeDistsToBipartite S.card :=
    ⟨A, by simp [ha], hav, rfl⟩
  have hle := (le_csSup (bdd_dists S.card) hm).trans (h S.card)
  obtain ⟨E, hEA, hBE, he⟩ := Nat.sInf_mem ⟨_, allEdgesMem A⟩
  have hEF : E.Finite := (Finset.finite_toSet _).subset (hEA.trans (edgeSet_sub_sym2 A hav))
  refine ⟨hEF.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card E hEF, he]
    exact hle
  · rw [Set.Finite.coe_toFinset]
    have hEq : (A.deleteEdges E).coe = (G.deleteEdges E).induce ↑S := by
      ext ⟨x,hx⟩ ⟨y,hy⟩
      change ((x ∈ S ∧ y ∈ S ∧ G.Adj x y) ∧ s(x,y) ∉ E) ↔ (G.deleteEdges E).Adj x y
      rw [_root_.SimpleGraph.deleteEdges_adj]
      exact ⟨fun q => ⟨q.1.2.2,q.2⟩, fun q => ⟨⟨hx,hy,q.1⟩,q.2⟩⟩
    exact hEq ▸ hBE
end Disproof

end Erdos74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := sorry
