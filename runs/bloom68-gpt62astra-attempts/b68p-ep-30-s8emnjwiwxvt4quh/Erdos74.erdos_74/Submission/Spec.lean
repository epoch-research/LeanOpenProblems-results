import FormalConjecturesUtil
import Submission.LocalBipartite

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

namespace Erdos74.Obstruction

variable {V : Type*} {G : SimpleGraph V}

private lemma edge_bound (A : G.Subgraph) (h : A.verts.Finite) :
    A.edgeSet ⊆ (↑(h.toFinset.sym2) : Set (Sym2 V)) := by
  classical
  intro e he
  apply Finset.mem_sym2_iff.mpr
  intro v hv
  exact h.mem_toFinset.mpr (Subgraph.mem_verts_of_mem_edge he hv)

private lemma all_edges_work (A : G.Subgraph) :
    A.edgeSet.ncard ∈ Erdos74.SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ?_, rfl⟩
  exact ⟨fun _ ↦ 0, fun {x y} h ↦ (h.2 h.1).elim⟩

private lemma dist_bdd (G : SimpleGraph V) (n : ℕ) :
    BddAbove (Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  classical
  refine ⟨(n+1).choose 2, ?_⟩
  rintro _ ⟨A, hn, hf, rfl⟩
  calc Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard :=
         Nat.sInf_le (all_edges_work A)
       _ ≤ (↑(hf.toFinset.sym2) : Set (Sym2 V)).ncard :=
         Set.ncard_le_ncard (edge_bound A hf) (Finset.finite_toSet _)
       _ = (n+1).choose 2 := by
         rw [Set.ncard_coe_finset, Finset.card_sym2, ← Set.ncard_eq_toFinset_card _ hf, hn]

/-- Apply the bound to the induced subgraph on `S` and take a minimizing deletion set. -/
lemma localCuts_of_bound {f : ℕ → ℕ}
    (bound : ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) :
    LocalCuts G f := by
  classical
  intro S
  let A := (⊤ : G.Subgraph).induce (↑S : Set V)
  have hva : A.verts = (↑S : Set V) := rfl
  have hfin : A.verts.Finite := hva ▸ S.finite_toSet
  have hcard : A.verts.ncard = S.card := by rw [hva, Set.ncard_coe_finset]
  have hmin := Nat.sInf_mem ⟨_, all_edges_work A⟩
  change Erdos74.SimpleGraph.minEdgeDistToBipartite A ∈
    Erdos74.SimpleGraph.edgeDistancesToBipartite A at hmin
  obtain ⟨E, hE, ⟨col⟩, heq⟩ := hmin
  have hEE : E.Finite := S.sym2.finite_toSet.subset <|
    hE.trans (by simpa [hva] using edge_bound A hfin)
  have hle : Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤
      Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G S.card :=
    le_csSup (dist_bdd G S.card) ⟨A, hcard, hfin, rfl⟩
  refine ⟨hEE.toFinset, ?_, fun x ↦ if hx : x ∈ A.verts then col ⟨x,hx⟩ else 0, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hEE, heq]
    exact hle.trans (bound S.card)
  · intro x hx y hy hxy hd
    have hx' : x ∈ A.verts := hx
    have hy' : y ∈ A.verts := hy
    simp only [hx', hy', dite_true]
    apply col.valid
    exact ⟨⟨hx, hy, hxy⟩, fun h ↦ hd (hEE.mem_toFinset.mpr h)⟩

end Erdos74.Obstruction

open Erdos74.Obstruction

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨V, G, htop, hbound⟩ := h slowF tends_slow
  have hc := (four_colorable G (localCuts_of_bound hbound)).chromaticNumber_le
  simp [htop] at hc
