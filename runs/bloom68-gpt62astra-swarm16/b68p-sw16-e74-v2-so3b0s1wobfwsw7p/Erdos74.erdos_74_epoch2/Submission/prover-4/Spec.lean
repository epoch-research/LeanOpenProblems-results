import FormalConjecturesUtil
import Submission.Slow
import Submission.GlobalHit
import Submission.Shells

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


/- Every finite subgraph has finitely many possible edge deletions. -/
private lemma spec_all_edges {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, .rfl, ?_, rfl⟩
  exact ⟨_root_.SimpleGraph.Coloring.mk (fun _ => 0) (by
    intro v w h
    change A.Adj v w ∧ s((v : V), (w : V)) ∉ A.edgeSet at h
    exact (h.2 h.1).elim)⟩

private lemma spec_edges_subset_finset {G : SimpleGraph V} (A : G.Subgraph)
    (h : A.verts.Finite) : A.edgeSet ⊆ (↑(h.toFinset.sym2) : Set (Sym2 V)) := by
  intro e he
  exact Finset.mem_sym2_iff.mpr (fun v hv => h.mem_toFinset.mpr <| A.mem_verts_of_mem_edge he hv)

private lemma spec_bdd (G : SimpleGraph V) (n : ℕ) :
    BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨(n+1).choose 2, ?_⟩
  rintro _ ⟨A, hn, h, rfl⟩
  refine (csInf_le' (spec_all_edges A)).trans ?_
  have hh := Set.ncard_le_ncard (spec_edges_subset_finset A h) (Finset.finite_toSet _)
  rwa [Set.ncard_coe_finset, Finset.card_sym2, ← Set.ncard_eq_toFinset_card A.verts h, hn] at hh

/-- Turn the finite extremal bound into an explicit approximate 2-coloring. -/
lemma approx_spec {G : SimpleGraph V} {f : ℕ → ℕ}
    (hb : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n)
    (S : Finset V) : ∃ (E : Finset (Sym2 V)) (c : V → Fin 2),
      E.card ≤ f S.card ∧
      ∀ ⦃v w : V⦄, v ∈ S → w ∈ S → G.Adj v w → s(v,w) ∉ E → c v ≠ c w := by
  classical
  let A := (⊤ : G.Subgraph).induce (S : Set V)
  have hm : SimpleGraph.minEdgeDistToBipartite A ≤ f S.card := by
    apply le_trans (le_csSup (spec_bdd G S.card) ?_) (hb S.card)
    exact ⟨A, Set.ncard_coe_finset S, S.finite_toSet, rfl⟩
  have hex : SimpleGraph.minEdgeDistToBipartite A ∈ SimpleGraph.edgeDistancesToBipartite A :=
    csInf_mem ⟨_, spec_all_edges A⟩
  obtain ⟨E, hE, ⟨c⟩, hcard⟩ := hex
  have hfin : E.Finite := (Finset.finite_toSet _).subset (hE.trans (spec_edges_subset_finset A S.finite_toSet))
  refine ⟨hfin.toFinset, fun v => if hv : v ∈ S then c ⟨v,hv⟩ else 0, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card E hfin, hcard]; exact hm
  · intro v w hv hw had hnot
    simp only [dif_pos hv, dif_pos hw]
    apply c.valid
    exact ⟨⟨hv, hw, had⟩, fun h => hnot (hfin.mem_toFinset.mpr h)⟩

end Erdos74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro hc
  obtain ⟨f, hlim, hslow⟩ := E74.exists_slow (fun i => E74.hitBound (E74.shellL i) i)
  obtain ⟨V, G, htop, hprofile⟩ := hc f hlim
  have col : G.Colorable 4 := by
    apply E74.colorable_of_sparse_scales G
    intro i
    apply E74.localBipartize G
    intro W hW
    obtain ⟨E, c, hE, hcol⟩ := Erdos74.approx_spec hprofile W
    refine ⟨E, hE.trans (hslow i _ hW), fun x => finTwoEquiv (c x), ?_⟩
    intro x y hx hy hxy hnot heq
    exact hcol hx hy hxy hnot (finTwoEquiv.injective heq)
  exact G.chromaticNumber_ne_top_iff_exists.mpr ⟨4, col⟩ htop
