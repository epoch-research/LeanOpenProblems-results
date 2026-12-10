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

open Erdos74 Obstruction

variable {V : Type*} {G : SimpleGraph V}

private lemma edgeSet_finite (A : G.Subgraph) (h : A.verts.Finite) : A.edgeSet.Finite := by
  let := h.fintype
  rw [← A.image_coe_edgeSet_coe]
  exact (Set.toFinite _).image _

private lemma edgeBound (A : G.Subgraph) (h : A.verts.Finite) :
    A.edgeSet.ncard ≤ A.verts.ncard.choose 2 := by
  classical
  let := h.fintype
  calc
    A.edgeSet.ncard = (Sym2.map (Subtype.val : A.verts → V) '' A.coe.edgeSet).ncard := by
      rw [A.image_coe_edgeSet_coe]
    _ ≤ A.coe.edgeSet.ncard := Set.ncard_image_le
    _ = A.coe.edgeFinset.card := A.coe.edgeSet.ncard_eq_toFinset_card'
    _ ≤ (Fintype.card A.verts).choose 2 := A.coe.card_edgeFinset_le_card_choose_two
    _ = A.verts.ncard.choose 2 := by rw [A.verts.ncard_eq_toFinset_card', Set.toFinset_card]

/-- Deleting every edge is always a feasible choice in the infimum. -/
private lemma fullDeletion_mem (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ⟨Coloring.mk (fun _ => 0) ?_⟩, rfl⟩
  intro x y hxy
  change A.Adj _ _ ∧ s((x : V), (y : V)) ∉ A.edgeSet at hxy
  exact (hxy.2 (Subgraph.mem_edgeSet.mpr hxy.1)).elim

private lemma maxBounded (G : SimpleGraph V) (n : ℕ) :
    BddAbove (G.subgraphEdgeDistsToBipartite n) := by
  refine ⟨n.choose 2, ?_⟩
  rintro _ ⟨A, hA, hFin, rfl⟩
  exact (csInf_le (OrderBot.bddBelow _) (fullDeletion_mem A)).trans (hA ▸ edgeBound A hFin)

/-- The stated bound supplies an edge set hitting the odd walks on each finite vertex set. -/
lemma localEdits_of_maxBound {f : ℕ → ℕ}
    (hb : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) : LocalEdits G f := by
  classical
  intro S
  let A : G.Subgraph := (⊤ : G.Subgraph).induce (↑S : Set V)
  have hFin : A.verts.Finite := S.finite_toSet
  have hcard : A.verts.ncard = S.card := Set.ncard_coe_finset S
  have hmem : SimpleGraph.minEdgeDistToBipartite A ∈ G.subgraphEdgeDistsToBipartite S.card :=
    ⟨A, hcard, hFin, rfl⟩
  have hbd := (le_csSup (maxBounded G _) hmem).trans (hb _)
  obtain ⟨D, hD, hbip, hsize⟩ := csInf_mem ⟨_, fullDeletion_mem A⟩
  have hdcard : D.ncard ≤ f S.card := hsize ▸ hbd
  let hf := (edgeSet_finite A hFin).subset hD
  refine ⟨hf.toFinset, ?_, ?_⟩
  · rwa [← D.ncard_eq_toFinset_card hf]
  · intro x p hs ha
    -- The walk survives the deletion and restricts to the induced graph on S.
    let H := G.deleteEdges D
    let q := p.toDeleteEdges D (fun e he hd => ha e he (hf.mem_toFinset.mpr hd))
    have hqs (v) (hv : v ∈ q.support) : v ∈ (↑S : Set V) :=
      hs v (by simpa [q, Walk.toDeleteEdges] using hv)
    let q' := q.induce (↑S : Set V) hqs
    have hbip' : (H.induce (↑S : Set V)).IsBipartite := by
      obtain ⟨c⟩ := hbip
      refine ⟨Coloring.mk (fun v => c ⟨v, v.property⟩) ?_⟩
      intro v w h
      change (G.deleteEdges D).Adj v.val w.val at h
      have hh := deleteEdges_adj.mp h
      exact c.valid (show (A.deleteEdges D).coe.Adj ⟨v, v.property⟩ ⟨w, w.property⟩ from
        ⟨⟨v.property, w.property, hh.1⟩, hh.2⟩)
    have hlq : q'.length = p.length := by
      have hmap := congrArg Walk.length (q.map_induce (s := (↑S : Set V)) hqs)
      rw [Walk.length_map] at hmap
      simpa [q', q, Walk.toDeleteEdges] using hmap
    rw [← hlq]
    exact Nat.even_iff.mp (two_colorable_iff_forall_loop_even.mp hbip' _ q')

end Erdos74

open Erdos74.Obstruction in
theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨V, G, hchi, hgood⟩ := h slow slow_tendsto
  have hle := (colorable_four (Erdos74.localEdits_of_maxBound hgood)).chromaticNumber_le
  simp [hchi] at hle
