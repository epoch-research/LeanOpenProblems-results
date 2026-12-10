import FormalConjecturesUtil
import Submission.BipartiteLayers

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

namespace Erdos74Counterexample

open SimpleGraph Erdos74

universe u
variable {V : Type u} {G : SimpleGraph V} {f : ℕ → ℕ}

/-- Deleting all edges is always admissible, so the infimum is over a nonempty set. -/
theorem edge_full (A : G.Subgraph) : A.edgeSet.ncard ∈ Erdos74.SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩, rfl⟩
  intro v w h
  exact False.elim (h.2 h.1)

theorem edge_bound (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet.Finite ∧ A.edgeSet.ncard ≤ A.verts.ncard.choose 2 := by
  classical
  let _ := hA.fintype
  have h0 : A.coe.edgeSet.Finite := Set.toFinite _
  rw [← A.image_coe_edgeSet_coe]
  refine ⟨h0.image _, (Set.ncard_image_le h0).trans ?_⟩
  rw [Set.ncard_eq_toFinset_card' A.verts, Set.toFinset_card, Set.ncard_eq_toFinset_card' A.coe.edgeSet]
  exact A.coe.card_edgeFinset_le_card_choose_two

/-- The sets of costs entering the supremum at order `n` are bounded by `n.choose 2`.
Thus the specified local bound gives an actual edge-deletion witness. -/
theorem extract_deletion (hG : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n)
    (A : G.Subgraph) (hA : A.verts.Finite) :
    ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ (A.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ f A.verts.ncard := by
  have bdd (n : ℕ) : BddAbove (G.subgraphEdgeDistsToBipartite n) := by
    refine ⟨n.choose 2, ?_⟩
    rintro _ ⟨B, hB, finB, rfl⟩
    exact (Nat.sInf_le (edge_full B)).trans (hB ▸ (edge_bound B finB).2)
  have hm : Erdos74.SimpleGraph.minEdgeDistToBipartite A ∈ G.subgraphEdgeDistsToBipartite A.verts.ncard := ⟨A, rfl, hA, rfl⟩
  have hle := (le_csSup (bdd _) hm).trans (hG _)
  have hne : (Erdos74.SimpleGraph.edgeDistancesToBipartite A).Nonempty := ⟨_, edge_full A⟩
  obtain ⟨E, hE, hb, hcard⟩ := Nat.sInf_mem hne
  change sInf (Erdos74.SimpleGraph.edgeDistancesToBipartite A) ≤ f A.verts.ncard at hle
  exact ⟨E, hE, hb, hcard.le.trans hle⟩

/-- Mark the endpoints of the edges in a deletion witness. -/
theorem approx (hG : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) (W : Finset V) :
    ∃ D : Finset V, D.card ≤ 2 * f W.card ∧ Good (Safe G.Adj D) W := by
  classical
  let A := (⊤ : G.Subgraph).induce (W : Set V)
  have hv : A.verts.Finite := W.finite_toSet
  obtain ⟨E, hE, ⟨c⟩, hk⟩ := extract_deletion hG A hv
  have hfin := (edge_bound A hv).1.subset hE
  let D := hfin.toFinset.biUnion Sym2.toFinset
  have hd := Finset.card_biUnion_le_card_mul hfin.toFinset Sym2.toFinset 2
    (fun e _ => by rw [Sym2.card_toFinset]; split <;> decide)
  have hD : D.card ≤ 2 * f W.card := by
    rw [← Set.ncard_eq_toFinset_card E hfin] at hd
    change E.ncard ≤ f (W : Set V).ncard at hk
    rw [Set.ncard_coe_finset] at hk
    exact hd.trans ((Nat.mul_le_mul_right 2 hk).trans_eq (Nat.mul_comm _ _))
  let col (x : V) := if hx : x ∈ W then c ⟨x, hx⟩ else 0
  refine ⟨D, hD, col, ?_⟩
  intro x hx y hy hxy
  have hn : s(x, y) ∉ E := by
    intro he
    have he' : s(x, y) ∈ hfin.toFinset := hfin.mem_toFinset.mpr he
    apply hxy.2
    exact ⟨Finset.mem_biUnion.mpr ⟨_, he', Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..)⟩,
      Finset.mem_biUnion.mpr ⟨_, he', Sym2.mem_toFinset.mpr (Sym2.mem_mk_right ..)⟩⟩
  have ha : (A.deleteEdges E).Adj x y := ⟨⟨hx, hy, Subgraph.top_adj.mpr hxy.1⟩, hn⟩
  have hc := c.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) ha
  simpa [col, show x ∈ W from hx, show y ∈ W from hy] using hc

end Erdos74Counterexample

open Erdos74Counterexample in
theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨V, G, hχ, hG⟩ := h budget budget_diverges
  have h4 : G.Colorable 4 := four_colorable_of_approx G (approx hG)
  exact (chromaticNumber_ne_top_iff_exists.mpr ⟨4, h4⟩) hχ
