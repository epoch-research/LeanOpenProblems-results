import FormalConjecturesUtil
import Submission.Shells
import Submission.Compress
import Submission.Compact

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

private theorem allEdges_mem {G : SimpleGraph V} (A : Subgraph G) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ?_, rfl⟩
  refine ⟨Coloring.mk (fun _ => 0) ?_⟩
  intro a b hab
  change A.Adj a.val b.val ∧ s(a.val,b.val) ∉ A.edgeSet at hab
  exact (hab.2 hab.1).elim

private theorem edgeSize {G : SimpleGraph V} (A : Subgraph G) (hA : A.verts.Finite) :
    A.edgeSet.Finite ∧ A.edgeSet.ncard ≤ A.verts.ncard * A.verts.ncard := by
  let p (v : V × V) : Sym2 V := s(v.1,v.2)
  have sub : A.edgeSet ⊆ p '' (A.verts ×ˢ A.verts) := by
    intro e
    induction e using Sym2.ind with
    | h x y =>
      intro hxy
      exact ⟨(x,y), ⟨A.edge_vert hxy, A.edge_vert (A.adj_symm hxy)⟩, rfl⟩
  have hP := hA.prod hA
  have hI := hP.image p
  exact ⟨hI.subset sub, (Set.ncard_le_ncard sub hI).trans ((Set.ncard_image_le hP).trans_eq Set.ncard_prod)⟩

private theorem few_of_bound (G : SimpleGraph V) (f : ℕ → ℕ)
    (hf : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) (s : Finset V) :
    FewOn G (s : Set V) (f s.card) := by
  classical
  let A := (⊤ : G.Subgraph).induce (s : Set V)
  have hb (n : ℕ) : BddAbove (G.subgraphEdgeDistsToBipartite n) := by
    refine ⟨n*n, ?_⟩
    rintro _ ⟨B,hB,hF,rfl⟩
    exact (Nat.sInf_le (allEdges_mem B)).trans (by simpa only [hB] using (edgeSize B hF).2)
  have hm : SimpleGraph.minEdgeDistToBipartite A ≤ f s.card :=
    (le_csSup (hb _) ⟨A, by simp [A], s.finite_toSet, rfl⟩).trans (hf _)
  obtain ⟨E, hE, ⟨col⟩, heq⟩ := Nat.sInf_mem ⟨A.edgeSet.ncard, allEdges_mem A⟩
  have hEF := (edgeSize A s.finite_toSet).1.subset hE
  let c (x : V) : Bool := if hx : x ∈ s then finTwoEquiv (col ⟨x,hx⟩) else false
  refine ⟨c, hEF.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card E hEF, heq]; exact hm
  · intro x y hx hy hxy h
    change x ∈ s at hx
    change y ∈ s at hy
    change (if h : x ∈ s then finTwoEquiv (col ⟨_, h⟩) else false) =
      (if h : y ∈ s then finTwoEquiv (col ⟨_, h⟩) else false) at h
    rw [dif_pos hx, dif_pos hy] at h
    rw [Set.Finite.mem_toFinset]
    by_contra he
    have ha : (A.deleteEdges E).coe.Adj ⟨x,hx⟩ ⟨y,hy⟩ := ⟨⟨hx, hy, hxy⟩, he⟩
    exact col.valid ha (finTwoEquiv.injective h)

private theorem slow_bound (g : ℕ → ℕ) : ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
    ∀ t n, n ≤ g t → f n ≤ t := by
  have hex (n : ℕ) : ∃ t : ℕ, n ≤ max (g t) t := ⟨n, le_max_right ..⟩
  let f (n : ℕ) := Nat.find (hex n)
  refine ⟨f, tendsto_atTop.2 ?_, fun t n h => Nat.find_min' (hex n) (h.trans (le_max_left ..))⟩
  intro k
  filter_upwards [eventually_ge_atTop (1 + (Finset.range k).sup (fun t => max (g t) t))] with n hn
  by_contra! hl
  have h₁ := Finset.le_sup (f := fun t => max (g t) t) (Finset.mem_range.mpr hl)
  have h₂ : n ≤ max (g (f n)) (f n) := Nat.find_spec (hex n)
  omega

end Erdos74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  obtain ⟨f, hf, hslow⟩ := Erdos74.slow_bound fun t =>
    Erdos74.witnessBound (2*(t+1)) (Erdos74.radius (t+1)) t
  intro h
  obtain ⟨V, G, hχ, hb⟩ := h f hf
  have hc : G.Colorable 4 := by
    apply Erdos74.fourColor_of_finite G
    apply Erdos74.fourColor_on_finset_of_local_red G
    intro t D hD
    apply Erdos74.compress D hD
    intro S hS
    obtain ⟨c, E, hcard, hbad⟩ := Erdos74.few_of_bound G f hb S
    exact ⟨c, E, hcard.trans (hslow t _ hS), hbad⟩
  have hle := chromaticNumber_le_iff_colorable.mpr hc
  rw [hχ] at hle
  exact (not_le_of_gt (ENat.natCast_lt_top 4)) hle
