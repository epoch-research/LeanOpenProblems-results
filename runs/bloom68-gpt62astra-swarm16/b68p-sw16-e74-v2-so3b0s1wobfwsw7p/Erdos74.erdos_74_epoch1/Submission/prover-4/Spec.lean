import FormalConjecturesUtil
import Submission.ShortDeletion
import Submission.E74Slow
import Submission.Centers
import Submission.Layers
import Submission.VertexRegion
import Submission.Outside
import Submission.UnionBalls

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

namespace Erdos74

variable {W : Type*} {G : SimpleGraph W}

private theorem allEdges_admissible (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ?_, rfl⟩
  refine ⟨SimpleGraph.Coloring.mk (fun _ ↦ (0 : Fin 2)) ?_⟩
  intro a b hab
  exact (hab.2 hab.1).elim

private theorem subEdges_subset (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet ⊆ (hA.toFinset.sym2 : Set (Sym2 W)) := by
  intro e he
  apply Finset.mem_sym2_iff.mpr
  intro v hv
  exact hA.mem_toFinset.mpr (A.mem_verts_of_mem_edge he hv)

private theorem subgraphDists_bdd (n : ℕ) :
    BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  classical
  refine ⟨(n + 1).choose 2, ?_⟩
  rintro _ ⟨A, hcard, hfin, rfl⟩
  refine (csInf_le' (allEdges_admissible A)).trans ?_
  calc
    A.edgeSet.ncard ≤ (hfin.toFinset.sym2 : Set (Sym2 W)).ncard :=
      Set.ncard_le_ncard (subEdges_subset A hfin) (Finset.finite_toSet _)
    _ = (n + 1).choose 2 := by
      simp only [Set.ncard_coe_finset, Finset.card_sym2, ← hcard]
      congr 2
      exact (Set.ncard_coe_finset hfin.toFinset ▸ by rw [Set.Finite.coe_toFinset])

/-- Extract an attaining finite deletion set for the induced graph on `X`. -/
theorem localDeletion (G : SimpleGraph W) (f : ℕ → ℕ)
    (h : ∀ n, SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) (X : Finset W) :
    ∃ E : Finset (Sym2 W), E.card ≤ f X.card ∧
      ((G.deleteEdges (E : Set (Sym2 W))).induce (X : Set W)).IsBipartite := by
  classical
  let A := (⊤ : G.Subgraph).induce (X : Set W)
  have hfin : A.verts.Finite := X.finite_toSet
  have hm : SimpleGraph.minEdgeDistToBipartite A ≤ f X.card := by
    refine (le_csSup (subgraphDists_bdd X.card) ?_).trans (h _)
    exact ⟨A, Set.ncard_coe_finset _, hfin, rfl⟩
  have hl : SimpleGraph.minEdgeDistToBipartite A ∈ SimpleGraph.edgeDistancesToBipartite A :=
    csInf_mem ⟨_, allEdges_admissible A⟩
  rcases hl with ⟨E, hsub, hb, hcard⟩
  have hef : E.Finite := (Finset.finite_toSet hfin.toFinset.sym2).subset <|
    hsub.trans (subEdges_subset A hfin)
  refine ⟨hef.toFinset, ?_, ?_⟩
  · have hc := Set.ncard_coe_finset hef.toFinset
    rw [Set.Finite.coe_toFinset] at hc
    exact hc ▸ hcard ▸ hm
  · rw [Set.Finite.coe_toFinset]
    refine hb.mono_left ?_
    intro x y hxy
    exact ⟨⟨x.2, y.2, (SimpleGraph.deleteEdges_adj.mp hxy).1⟩,
      (SimpleGraph.deleteEdges_adj.mp hxy).2⟩

/-- The endpoints of the successive deletion sets provide centers for expanding
regions. Each new layer avoids the previous deletion and is covered there by
a controlled number of balls, hence is bipartite. -/
private theorem four_colorable_of_short_deletions (G : SimpleGraph W)
    (h : ∀ i : ℕ, ∃ E : Finset (Sym2 W), E.card ≤ i ∧
      ∀ (x : W) (p : (G.deleteEdges E).Walk x x), p.length ≤ protectionLength i → Even p.length) :
    G.Colorable 4 := by
  choose E he hwalk using h
  obtain ⟨S,h0,hS,hend,hcard⟩ := exists_edgeCenters E he
  let U (i : ℕ) := vertexRegion G (S i) i
  apply layerColorable G U
  · simp [U, h0]
  · exact fun i _ _ hx hxy => vertexRegion_adj G (hS i) hx hxy
  · intro i
    apply vertexRegion_layer_bipartite G (S i) (S (i+1)) i (E i) (hend i) (hS i)
    apply color_union_balls (G.deleteEdges (E i)) (S (i+1)) (i+1)
    intro x p hp
    exact hwalk i x p (hp.trans (protectionLength_covers (hcard (i+1))))
  · apply outsideColorable G U E protectionLength _ _ hwalk
    · exact fun i _ _ hxy => vertexRegion_mem G (hend i hxy) i
    · exact fun m => ⟨m, protectionLength_unbounded m⟩

end Erdos74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  let N (i : ℕ) := (Erdos74.protectionLength i + 1)^(i+1)
  obtain ⟨f, hf, hsmall⟩ := Erdos74.exists_slowly_diverging N
  obtain ⟨V, G, hχ, hdist⟩ := h f hf
  apply (chromaticNumber_ne_top_iff_exists.mpr ⟨4, ?_⟩) hχ
  apply Erdos74.four_colorable_of_short_deletions
  intro i
  apply Erdos74.short_deletion_of_local G _ i
  intro X hX
  obtain ⟨E, hE, hB⟩ := Erdos74.localDeletion G f hdist X
  exact ⟨E, hE.trans (hsmall i X.card hX), hB⟩
