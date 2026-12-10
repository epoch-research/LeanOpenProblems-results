import FormalConjecturesUtil
import Submission.Obstruction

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

private lemma allEdgeCount_mem {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, (fun _ hx ↦ hx), ?_, rfl⟩
  refine ⟨SimpleGraph.Coloring.mk (fun _ ↦ (0 : Fin 2)) ?_⟩
  intro v w h
  exact (h.2 (SimpleGraph.Subgraph.mem_edgeSet.mpr h.1)).elim

private lemma edgeCount_le_choose {G : SimpleGraph V} (A : G.Subgraph)
    (hA : A.verts.Finite) : A.edgeSet.ncard ≤ A.verts.ncard.choose 2 := by
  classical
  let _ := hA.fintype
  calc
    A.edgeSet.ncard = (Sym2.map Subtype.val '' A.coe.edgeSet).ncard := by rw [A.image_coe_edgeSet_coe]
    _ ≤ A.coe.edgeSet.ncard := Set.ncard_image_le (Set.toFinite _)
    _ = A.coe.edgeFinset.card := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, edgeFinset_card]
    _ ≤ (Fintype.card A.verts).choose 2 := card_edgeFinset_le_card_choose_two
    _ = A.verts.ncard.choose 2 := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- Extract the bipartizing deletion sets from the bound on the suprema of minima. -/
private lemma hasDeletionBound_of_profile {G : SimpleGraph V} {f : ℕ → ℕ}
    (h : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) : Obstruction.HasDeletionBound G f := by
  classical
  have hb (n : ℕ) : BddAbove (G.subgraphEdgeDistsToBipartite n) := by
    refine ⟨n.choose 2, ?_⟩
    rintro _ ⟨B, hBn, hB, rfl⟩
    exact (Nat.sInf_le (allEdgeCount_mem B)).trans (hBn ▸ edgeCount_le_choose B hB)
  intro A hA
  have hmem : SimpleGraph.minEdgeDistToBipartite A ∈ G.subgraphEdgeDistsToBipartite A.verts.ncard :=
    ⟨A, rfl, hA, rfl⟩
  have hle := (le_csSup (hb _) hmem).trans (h _)
  obtain ⟨E, hE, hr, heq⟩ := Nat.sInf_mem
    (show (SimpleGraph.edgeDistancesToBipartite A).Nonempty from ⟨_, allEdgeCount_mem A⟩)
  exact ⟨E, hE, heq.trans_le hle, hr⟩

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

open Erdos74.Obstruction in
theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨V, G, hχ, hG⟩ := h (slow certificateBound) (tendsto_slow certificateBound)
  have hc := fourColorable_of_localBound G (Erdos74.hasDeletionBound_of_profile hG)
  have hle := hc.chromaticNumber_le
  simp [hχ] at hle
