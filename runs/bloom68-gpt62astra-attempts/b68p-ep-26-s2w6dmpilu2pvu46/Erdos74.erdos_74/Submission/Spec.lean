import FormalConjecturesUtil
import Submission.SlowBudget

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

open Erdos74

variable {V : Type*}

/-- Deleting all the edges is always an admissible bipartite deletion. -/
private lemma delete_all_mem {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, subset_rfl, ⟨.mk (fun _ ↦ 0) ?_⟩, rfl⟩
  intro x y h
  exact False.elim (h.2 h.1)

private lemma edgeSet_sub_sym2 {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet ⊆ A.verts.sym2 := by
  rintro ⟨x, y⟩ he
  exact ⟨A.edge_vert he, A.edge_vert (A.adj_symm he)⟩

private lemma finite_sym2_verts {G : SimpleGraph V} (A : G.Subgraph) (h : A.verts.Finite) :
    A.verts.sym2.Finite := by
  rw [Set.sym2_eq_mk_image]
  exact (h.prod h).image _

private lemma edgeDist_bound {G : SimpleGraph V} (A : G.Subgraph) (h : A.verts.Finite) :
    SimpleGraph.minEdgeDistToBipartite A ≤ A.verts.ncard * A.verts.ncard := by
  calc
    SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard :=
      csInf_le (OrderBot.bddBelow _) (delete_all_mem A)
    _ ≤ A.verts.sym2.ncard := Set.ncard_le_ncard (edgeSet_sub_sym2 A) (finite_sym2_verts A h)
    _ ≤ _ := by
      rw [Set.sym2_eq_mk_image, ← Set.ncard_prod]
      exact Set.ncard_image_le (h.prod h)

/-- Apply the maximum bound to the induced subgraph on the finite test set. -/
lemma localBudget_of_max_bound {G : SimpleGraph V} {f : ℕ → ℕ}
    (hp : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) : LocalBudget G f := by
  classical
  intro S
  let A := (⊤ : G.Subgraph).induce (S : Set V)
  have hA : A.verts.Finite := S.finite_toSet
  have hcard : A.verts.ncard = S.card := Set.ncard_coe_finset S
  have hmem : SimpleGraph.minEdgeDistToBipartite A ∈ G.subgraphEdgeDistsToBipartite S.card :=
    ⟨A, hcard, hA, rfl⟩
  have hb : BddAbove (G.subgraphEdgeDistsToBipartite S.card) := by
    refine ⟨S.card * S.card, ?_⟩
    rintro a ⟨B, h1, h2, rfl⟩
    simpa [← h1] using edgeDist_bound B h2
  have hdist := (le_csSup hb hmem).trans (hp S.card)
  obtain ⟨D, hD, ⟨col⟩, heq⟩ :=
    csInf_mem (s := SimpleGraph.edgeDistancesToBipartite A) ⟨_, delete_all_mem A⟩
  have hfin := (finite_sym2_verts A hA).subset (hD.trans (edgeSet_sub_sym2 A))
  refine ⟨hfin.toFinset, ?_, fun v ↦ if hv : v ∈ A.verts then col ⟨v, hv⟩ else 0, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin, heq]
    exact hdist
  · intro x hx y hy hxy hd
    have hx' : x ∈ A.verts := hx
    have hy' : y ∈ A.verts := hy
    simp only [dif_pos hx', dif_pos hy']
    exact col.valid ⟨⟨hx, hy, hxy⟩, by simpa using hd⟩

end Erdos74.Obstruction

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨V, G, htop, hbound⟩ := h Erdos74.Obstruction.diverger Erdos74.Obstruction.diverger_tendsto
  have hfour : G.Colorable 4 :=
    Erdos74.Obstruction.four_color (Erdos74.Obstruction.localBudget_of_max_bound hbound)
  exact (G.chromaticNumber_ne_top_iff_exists.mpr ⟨4, hfour⟩) htop
