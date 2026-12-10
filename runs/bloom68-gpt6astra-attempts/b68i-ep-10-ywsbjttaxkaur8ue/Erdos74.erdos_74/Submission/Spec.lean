import FormalConjecturesUtil
import Submission.SlowBound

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

namespace Semantics

variable {G : SimpleGraph V}

lemma edgeSet_subset_pair_image (A : G.Subgraph) :
    A.edgeSet ⊆ (fun p : V × V => s(p.1, p.2)) '' (A.verts ×ˢ A.verts) := by
  intro e he
  induction e using Sym2.ind with
  | h a b =>
    exact ⟨(a, b), ⟨A.edge_vert he, A.edge_vert he.symm⟩, rfl⟩

lemma edgeSet_finite (A : G.Subgraph) (hA : A.verts.Finite) : A.edgeSet.Finite :=
  ((hA.prod hA).image _).subset (edgeSet_subset_pair_image A)

lemma edgeSet_ncard_le (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet.ncard ≤ A.verts.ncard * A.verts.ncard := by
  calc
    A.edgeSet.ncard ≤
        ((fun p : V × V => s(p.1, p.2)) '' (A.verts ×ˢ A.verts)).ncard :=
      Set.ncard_le_ncard (edgeSet_subset_pair_image A) ((hA.prod hA).image _)
    _ ≤ (A.verts ×ˢ A.verts).ncard := Set.ncard_image_le (hA.prod hA)
    _ = A.verts.ncard * A.verts.ncard := Set.ncard_prod

lemma delete_all_isBipartite (A : G.Subgraph) : (A.deleteEdges A.edgeSet).coe.IsBipartite := by
  refine ⟨Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
  intro a b hab
  exact (hab.2 hab.1).elim

lemma distances_nonempty (A : G.Subgraph) : (SimpleGraph.edgeDistancesToBipartite A).Nonempty :=
  ⟨A.edgeSet.ncard, A.edgeSet, Set.Subset.rfl, delete_all_isBipartite A, rfl⟩

lemma min_le_iff (A : G.Subgraph) (k : ℕ) :
    SimpleGraph.minEdgeDistToBipartite A ≤ k ↔
      ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧
        (A.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ k := by
  constructor
  · intro hk
    obtain ⟨E, hE, hb, heq⟩ := Nat.sInf_mem (distances_nonempty A)
    exact ⟨E, hE, hb, heq.symm ▸ hk⟩
  · rintro ⟨E, hE, hb, hk⟩
    exact (Nat.sInf_le (s := SimpleGraph.edgeDistancesToBipartite A) ⟨E, hE, hb, rfl⟩).trans hk

lemma min_le_edgeSet_ncard (A : G.Subgraph) :
    SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard :=
  (min_le_iff A _).2 ⟨A.edgeSet, Set.Subset.rfl, delete_all_isBipartite A, le_rfl⟩

lemma subgraph_distances_bddAbove (G : SimpleGraph V) (n : ℕ) :
    BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n * n, ?_⟩
  rintro k ⟨A, hn, hA, rfl⟩
  simpa [hn] using (min_le_edgeSet_ncard A).trans (edgeSet_ncard_le A hA)

lemma max_le_iff (G : SimpleGraph V) (n k : ℕ) :
    SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ k ↔
      ∀ A : G.Subgraph, A.verts.ncard = n → A.verts.Finite →
        ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧
          (A.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ k := by
  rw [SimpleGraph.maxSubgraphEdgeDistToBipartite,
    csSup_le_iff' (subgraph_distances_bddAbove G n)]
  constructor
  · intro h A hn hA
    exact (min_le_iff A k).1 (h _ ⟨A, hn, hA, rfl⟩)
  · intro h d hd
    obtain ⟨A, hn, hA, rfl⟩ := hd
    exact (min_le_iff A k).2 (h A hn hA)

lemma forall_max_le_iff (G : SimpleGraph V) (f : ℕ → ℕ) :
    (∀ n, SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) ↔
      ∀ A : G.Subgraph, A.verts.Finite →
        ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧
          (A.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ f A.verts.ncard := by
  constructor
  · intro h A hA
    exact (max_le_iff G _ _).1 (h _) A rfl hA
  · intro h n
    apply (max_le_iff G n (f n)).2
    intro A hn hA
    simpa [hn] using h A hA

end Semantics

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

end Erdos74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨V, G, hχ, hG⟩ := h Erdos74Proof.counterexampleFunction
    Erdos74Proof.counterexampleFunction_tendsto
  have hlocal : Erdos74Proof.LocalBound G Erdos74Proof.counterexampleFunction :=
    (Erdos74.Semantics.forall_max_le_iff G _).mp hG
  have hc := Erdos74Proof.colorable_of_localBound hlocal
  simpa [hχ] using hc.chromaticNumber_le

