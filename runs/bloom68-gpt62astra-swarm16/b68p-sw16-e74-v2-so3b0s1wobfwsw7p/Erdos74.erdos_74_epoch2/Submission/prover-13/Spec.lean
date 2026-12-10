import FormalConjecturesUtil
import Submission.Slow
import Submission.Shells
import Submission.GlobalHit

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


private theorem edge_size_bound {G : SimpleGraph V} (A : G.Subgraph) (h : A.verts.Finite) :
    A.edgeSet.Finite ∧ A.edgeSet.ncard ≤ A.verts.ncard * A.verts.ncard := by
  let p : V × V → Sym2 V := fun t => s(t.1,t.2)
  have hp : A.edgeSet ⊆ p '' (A.verts ×ˢ A.verts) := by
    intro e he
    induction e using Sym2.ind with | h a b =>
    have hab : A.Adj a b := he
    exact ⟨(a,b), ⟨A.edge_vert hab, A.edge_vert hab.symm⟩, rfl⟩
  have hq := (h.prod h).image p
  exact ⟨hq.subset hp, (Set.ncard_le_ncard hp hq).trans <| (Set.ncard_image_le (h.prod h)).trans
    (by rw [Set.ncard_prod])⟩

private theorem all_faults_allowed {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ⟨.mk (fun _ => 0) ?_⟩, rfl⟩
  intro x y h
  exact (h.2 h.1).elim

private theorem bounds_on_distances (G : SimpleGraph V) (n : ℕ) :
    BddAbove (G.subgraphEdgeDistsToBipartite n) := by
  use n*n
  rintro m ⟨A, hA, hfin, rfl⟩
  exact (Nat.sInf_le (all_faults_allowed A)).trans (hA ▸ (edge_size_bound A hfin).2)

/-- On every finite vertex set, a bound on the quantity in the question supplies
    a two-labeling proper outside a small explicit family of edges. -/
theorem sparse_edges_of_bound {G : SimpleGraph V} {f : ℕ → ℕ}
    (h : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) (W : Finset V) :
    ∃ E : Finset (Sym2 V), E.card ≤ f W.card ∧ ∃ c : V → Bool,
      ∀ ⦃x y : V⦄, x ∈ W → y ∈ W → G.Adj x y → s(x,y) ∉ E → c x ≠ c y := by
  classical
  let A := (⊤ : G.Subgraph).induce (W : Set V)
  have hA : A.verts.ncard = W.card := Set.ncard_coe_finset W
  have hfin : A.verts.Finite := W.finite_toSet
  have hmem : SimpleGraph.minEdgeDistToBipartite A ∈ G.subgraphEdgeDistsToBipartite W.card :=
    ⟨A, hA, hfin, rfl⟩
  have hdist := (le_csSup (bounds_on_distances G W.card) hmem).trans (h W.card)
  obtain ⟨D, hD, ⟨c⟩, hc⟩ := Nat.sInf_mem ⟨_, all_faults_allowed A⟩
  have hDf := (edge_size_bound A hfin).1.subset hD
  refine ⟨hDf.toFinset, ?_,
    fun v => if hv : v ∈ W then finTwoEquiv (c ⟨v, hv⟩) else false, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hDf, hc]
    exact hdist
  · intro x y hx hy hxy hne
    simp only [dif_pos hx, dif_pos hy, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    apply c.valid
    exact ⟨⟨hx, hy, hxy⟩, by change s(x,y) ∉ D; simpa only [Set.Finite.mem_toFinset] using hne⟩

/-- The finite subgraph compactness theorem in terms of global labeling functions
    which only need to be proper on their respective finite vertex sets. -/
theorem colorable_of_finite_palettes {G : SimpleGraph V} {k : ℕ}
    (h : ∀ W : Finset V, ∃ c : V → Fin k,
      ∀ ⦃x y : V⦄, x ∈ W → y ∈ W → G.Adj x y → c x ≠ c y) : G.Colorable k := by
  classical
  apply nonempty_hom_of_forall_finite_subgraph_hom
  intro A hfin
  let c := (h hfin.toFinset).choose
  refine SimpleGraph.Coloring.mk (fun v => c v.val) ?_
  intro x y hxy
  exact (h hfin.toFinset).choose_spec (hfin.mem_toFinset.mpr x.2)
    (hfin.mem_toFinset.mpr y.2) (A.adj_sub hxy)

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
  intro hall
  obtain ⟨f, hf, hslow⟩ := E74.exists_slow (fun i => E74.hitBound (E74.shellL i) i)
  obtain ⟨V, G, hχ, hG⟩ := hall f hf
  have hc : G.Colorable 4 := by
    apply E74.colorable_of_sparse_scales G
    intro i
    apply E74.localBipartize G (E74.shellL i) i
    intro W hW
    obtain ⟨E, hE, hcol⟩ := Erdos74.sparse_edges_of_bound hG W
    exact ⟨E, hE.trans (hslow i W.card hW), hcol⟩
  exact (G.chromaticNumber_ne_top_iff_exists.mpr ⟨4, hc⟩) hχ
