import FormalConjecturesUtil
import Submission.LayerColoring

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

end Erdos74

namespace Erdos74Bounds

universe u
variable {V : Type u} {G : SimpleGraph V}

private theorem delAll (A : G.Subgraph) : IsBipartite (A.deleteEdges A.edgeSet).coe := by
  refine ⟨Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
  intro v w h
  exact (h.2 h.1).elim

private theorem edgeBound (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet.Finite ∧ A.edgeSet.ncard ≤ A.verts.ncard * A.verts.ncard := by
  let s := A.verts ×ˢ A.verts
  let g : V × V → Sym2 V := fun (v,w) => s(v,w)
  have hs : s.Finite := hA.prod hA
  have h : A.edgeSet ⊆ g '' s := by
    intro e
    induction e using Sym2.ind with
    | h v w => intro he; exact ⟨(v,w), ⟨A.edge_vert he,A.edge_vert he.symm⟩,rfl⟩
  exact ⟨(hs.image g).subset h, (Set.ncard_le_ncard h (hs.image g)).trans <|
    (Set.ncard_image_le hs).trans_eq Set.ncard_prod⟩

open Erdos74

/-- The supremum in the statement bounds an actual deletion on each finite
subgraph: the deletion sizes on `n` vertices are bounded by `n * n`, and the
infimum defining the minimum is attained. -/
theorem finiteDeletion {f : ℕ → ℕ} (hg : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) :
    LocalDeletion G f := by
  classical
  intro A hA
  have allMem (B : G.Subgraph) : B.edgeSet.ncard ∈ Erdos74.SimpleGraph.edgeDistancesToBipartite B :=
    ⟨B.edgeSet, Set.Subset.rfl, delAll B, rfl⟩
  have bdd (n : ℕ) : BddAbove (G.subgraphEdgeDistsToBipartite n) := by
    refine ⟨n*n, ?_⟩
    rintro k ⟨B, hn, hB, rfl⟩
    exact (Nat.sInf_le (allMem B)).trans (hn ▸ (edgeBound B hB).2)
  have hm : Erdos74.SimpleGraph.minEdgeDistToBipartite A ∈ G.subgraphEdgeDistsToBipartite A.verts.ncard :=
    ⟨A,rfl,hA,rfl⟩
  have hle := (le_csSup (bdd A.verts.ncard) hm).trans (hg A.verts.ncard)
  rcases Nat.sInf_mem ⟨_, allMem A⟩ with ⟨E,hE,hbi,heq⟩
  exact ⟨E, (edgeBound A hA).1.subset hE, hE, heq.symm ▸ hle, hbi⟩

end Erdos74Bounds

open Erdos74Bounds

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨V,G,hχ,hg⟩ := h slow slow_tendsto
  have hc := (colorable_of_slow (finiteDeletion hg)).chromaticNumber_le
  rw [hχ] at hc
  exact (by norm_num : ¬ (⊤ : ℕ∞) ≤ 4) hc
