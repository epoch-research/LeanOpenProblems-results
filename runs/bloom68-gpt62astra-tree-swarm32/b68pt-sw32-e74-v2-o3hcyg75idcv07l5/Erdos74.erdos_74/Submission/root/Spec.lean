import FormalConjecturesUtil
import Submission.Slow
import Submission.Branch
import Submission.Recur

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

/-
The obstruction for a sufficiently slowly growing budget

In a bounded-radius neighborhood of a bounded number of centers, failure of a
specified set of edge deletions has a bounded-size witness. Branching on the
edges of such witnesses also bounds the test size for *all* deletion sets of
size at most `k`. Choosing the budget slowly enough therefore ensures that a
radius-`rad (k+1)` neighborhood of `2*(k+1)` centers can be repaired with `k`
deletions, irrespective of the number of vertices in that neighborhood.

`E74.colorable_of_local` uses this decrease inductively. It cuts the neighborhood
along a shell free of endpoints of the new deletions, and joins a four-coloring
inside to a bipartite coloring outside, using disjoint pairs of colors at the
boundary. Below we connect the finite-set hypotheses in this argument to the
subgraph invariant in the question, and use compactness for the infinite graph.
-/

/-- All edges of a finite subgraph lie among the unordered pairs of its vertices. -/
private theorem edges_subset_sym2Verts {G : SimpleGraph V} (A : G.Subgraph) (h : A.verts.Finite) :
    A.edgeSet ⊆ ↑h.toFinset.sym2 := by
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro hxy
    apply Finset.mk_mem_sym2_iff.mpr
    exact ⟨h.mem_toFinset.mpr (A.edge_vert hxy), h.mem_toFinset.mpr (A.edge_vert hxy.symm)⟩

private theorem delAll_mem {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A :=
  ⟨A.edgeSet, Set.Subset.rfl, ⟨fun _ ↦ 0, fun {_ _} h ↦ (h.2 h.1).elim⟩, rfl⟩

private theorem dists_bddAbove (G : SimpleGraph V) (n : ℕ) :
    BddAbove (G.subgraphEdgeDistsToBipartite n) := by
  refine ⟨(n+1).choose 2, ?_⟩
  rintro m ⟨A, hA, hfin, rfl⟩
  calc
    _ ≤ A.edgeSet.ncard := Nat.sInf_le (delAll_mem A)
    _ ≤ (hfin.toFinset.sym2 : Set (Sym2 V)).ncard :=
      Set.ncard_le_ncard (edges_subset_sym2Verts A hfin)
    _ = (n+1).choose 2 := by
      rw [Set.ncard_coe_finset, Finset.card_sym2, ← Set.ncard_eq_toFinset_card _ hfin, hA]

/-- The bound on the maximum gives a Boolean coloring and a bounded finset
of exceptional edges on each specified finite vertex set. -/
theorem repair_of_maxEdgeDist_le {G : SimpleGraph V} {f : ℕ → ℕ}
    (h : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) (W : Finset V) :
    E74.Repair G W (f W.card) := by
  classical
  let A := (⊤ : G.Subgraph).induce (W : Set V)
  have hmin : SimpleGraph.minEdgeDistToBipartite A ≤ f W.card := by
    apply le_trans (le_csSup (dists_bddAbove G W.card) _) (h W.card)
    exact ⟨A, Set.ncard_coe_finset W, W.finite_toSet, rfl⟩
  obtain ⟨E,he,⟨c⟩,hcard⟩ := Nat.sInf_mem (s := SimpleGraph.edgeDistancesToBipartite A)
    ⟨_, delAll_mem A⟩
  have hE : E.Finite := (W.finite_toSet.toFinset.sym2.finite_toSet.subset
    (edges_subset_sym2Verts A W.finite_toSet)).subset he
  refine ⟨hE.toFinset, ?_, fun x ↦ if hx : x ∈ W then finTwoEquiv (c ⟨x,hx⟩) else false, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hE, hcard]
    exact hmin
  · intro x y hx hy ha hed hxy
    simp only [dif_pos hx, dif_pos hy] at hxy
    have h' : (A.deleteEdges E).coe.Adj ⟨x,hx⟩ ⟨y,hy⟩ :=
      ⟨⟨hx, hy, ha⟩, fun hmem ↦ hed (hE.mem_toFinset.mpr hmem)⟩
    exact c.valid h' (finTwoEquiv.injective hxy)

private theorem repair_map_back {X : Type u} {G : SimpleGraph V} {H : SimpleGraph X}
    (e : X ↪ V) (he : ∀ ⦃a b⦄, H.Adj a b → G.Adj (e a) (e b)) (W : Finset X) (k : ℕ) :
    E74.Repair G (W.map e) k → E74.Repair H W k := by
  classical
  rintro ⟨D, hD, c, hc⟩
  refine ⟨D.preimage e.sym2Map e.sym2Map.injective.injOn, ?_, fun v => c (e v), ?_⟩
  · rw [Finset.card_preimage]
    exact (Finset.card_filter_le ..).trans hD
  · intro x y hx hy hxy hDxy hcxy
    exact hc (Finset.mem_map_of_mem e hx) (Finset.mem_map_of_mem e hy) (he hxy)
      (fun hed => hDxy (Finset.mem_preimage.mpr hed)) hcxy

/-- Use compactness of colorings by a fixed finite palette to pass from finite
subgraphs back to the full graph. -/
theorem not_top_of_slow (f : ℕ → ℕ)
    (h : ∀ {X : Type u} [Fintype X] (H : SimpleGraph X),
      (∀ W : Finset X, E74.Repair H W (f W.card)) → H.Colorable 4)
    (V : Type u) (G : SimpleGraph V) (hg : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) :
    G.chromaticNumber ≠ ⊤ := by
  classical
  apply chromaticNumber_ne_top_iff_exists.mpr
  refine ⟨4, nonempty_hom_of_forall_finite_subgraph_hom ?_⟩
  intro A hA
  letI := hA.fintype
  apply Classical.choice
  apply h A.coe
  intro W
  let e : A.verts ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  apply repair_map_back e (fun {_ _} ha => A.coe_adj_sub _ _ ha) W
  simpa only [Finset.card_map] using repair_of_maxEdgeDist_le hg (W.map e)

end Erdos74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  -- Invert the finite obstruction bounds: all sufficiently small test sets at
  -- the k-th scale get budget at most k, even though the budget diverges.
  obtain ⟨f, hf, hslow⟩ := E74.exists_slow (fun k => E74.bound k (E74.rad (k+1)))
  intro h
  obtain ⟨V, G, htop, hdist⟩ := h f hf
  refine Erdos74.not_top_of_slow f ?_ V G hdist htop
  intro X _ H hH
  apply E74.colorable_of_local H
  intro k S hS
  apply E74.local_repair H k (E74.rad (k+1)) _ S hS
  intro W hW
  obtain ⟨D, hD, hpatch⟩ := hH W
  exact ⟨D, hD.trans (hslow W.card k hW), hpatch⟩
