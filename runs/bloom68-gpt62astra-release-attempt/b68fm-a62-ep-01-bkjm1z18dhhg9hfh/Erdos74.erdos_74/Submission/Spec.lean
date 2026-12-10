import FormalConjecturesUtil
import Submission.Witness
import Submission.Scales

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

namespace Erdos74.Aux

variable {V : Type*} {G : SimpleGraph V}

/-- Deleting the entire edge set always gives an admissible distance. -/
private theorem allEdges_mem (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, subset_rfl, ⟨Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩, rfl⟩
  intro x y hxy
  exact (hxy.2 hxy.1).elim

private theorem edgeSet_bounds (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet.Finite ∧ A.edgeSet.ncard ≤ (A.verts.ncard + 1).choose 2 := by
  classical
  have hs : A.edgeSet ⊆ (↑hA.toFinset.sym2 : Set (Sym2 V)) := by
    intro e he
    exact Finset.mem_sym2_iff.mpr fun _ hx => hA.mem_toFinset.mpr
      (Subgraph.mem_verts_of_mem_edge he hx)
  refine ⟨hA.toFinset.sym2.finite_toSet.subset hs, ?_⟩
  simpa only [Set.ncard_coe_finset, Finset.card_sym2, ← Set.ncard_eq_toFinset_card _ hA]
    using Set.ncard_le_ncard hs hA.toFinset.sym2.finite_toSet

/-- The `sSup` in the problem definition is taken over a bounded set. -/
private theorem dists_bddAbove (G : SimpleGraph V) (n : ℕ) :
    BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨(n + 1).choose 2, ?_⟩
  rintro _ ⟨A, hcard, hfin, rfl⟩
  exact (Nat.sInf_le (allEdges_mem A)).trans (hcard ▸ (edgeSet_bounds A hfin).2)

/-- Translate the extrema in the statement into bounded repairs on vertex finsets. -/
private theorem local_of_max (G : SimpleGraph V) (N k : ℕ)
    (hm : ∀ n ≤ N, SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ k) : LocalBudget G N k := by
  classical
  intro S hS
  let A := (⊤ : G.Subgraph).induce (↑S : Set V)
  have hmem : SimpleGraph.minEdgeDistToBipartite A ∈
      SimpleGraph.subgraphEdgeDistsToBipartite G S.card :=
    ⟨A, by simp [A], S.finite_toSet, rfl⟩
  have hmin : SimpleGraph.minEdgeDistToBipartite A ≤ k :=
    (le_csSup (dists_bddAbove G S.card) hmem).trans (hm _ hS)
  have hopt : SimpleGraph.minEdgeDistToBipartite A ∈ SimpleGraph.edgeDistancesToBipartite A :=
    Nat.sInf_mem ⟨_, allEdges_mem A⟩
  obtain ⟨E, hsub, ⟨c⟩, heq⟩ := hopt
  have hf : E.Finite := (edgeSet_bounds A S.finite_toSet).1.subset hsub
  refine ⟨hf.toFinset, ?_, fun x => if hx : x ∈ S then c ⟨x, hx⟩ else 0, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hf, heq]
    exact hmin
  · intro x y hx hy hxy
    simp only [dif_pos hx, dif_pos hy]
    apply c.valid
    obtain ⟨hxy', he⟩ := deleteEdges_adj.mp hxy
    exact ⟨⟨hx, hy, hxy'⟩, fun h => he (hf.mem_toFinset.mpr h)⟩

/-- Given one vertex cutoff per budget `k`, let `f n` be the first budget whose
(enlarged) cutoff reaches `n`. Only finitely many cutoffs have index below `b`,
so eventually `f n` is at least `b`. -/
private theorem exists_slow (B : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ k n, n ≤ B k → f n ≤ k := by
  classical
  let M (k : ℕ) := max k (B k)
  have hex (n : ℕ) : ∃ k, n ≤ M k := ⟨n, le_max_left _ _⟩
  let f (n : ℕ) := Nat.find (hex n)
  refine ⟨f, tendsto_atTop_atTop.mpr ?_, fun k n hn => Nat.find_min' (hex n)
    (hn.trans (le_max_right _ _))⟩
  intro b
  refine ⟨(Finset.range b).sup M + 1, fun n hn => ?_⟩
  by_contra! hlt
  have hsup : M (f n) ≤ (Finset.range b).sup M := Finset.le_sup (Finset.mem_range.mpr hlt)
  have hreach : n ≤ M (f n) := Nat.find_spec (hex n)
  omega

end Erdos74.Aux

open Erdos74.Aux in
theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨f, hlim, hsmall⟩ := exists_slow (fun k => witnessBound k (scaleLen k))
  obtain ⟨V, G, hchrom, hmax⟩ := h f hlim
  have hscale (k : ℕ) := shortEven_of_local G k (scaleLen k)
    (local_of_max G _ _ fun n hn => (hmax n).trans (hsmall k n hn))
  choose D hcard hshort using hscale
  exact (chromaticNumber_ne_top_iff_exists.mpr ⟨4, colorable_of_scales G D hcard hshort⟩) hchrom
