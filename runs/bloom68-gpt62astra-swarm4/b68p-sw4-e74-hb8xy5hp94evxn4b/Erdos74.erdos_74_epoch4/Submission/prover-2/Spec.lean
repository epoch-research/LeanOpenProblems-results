import FormalConjecturesUtil
import Submission.Global
import Submission.Layers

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

universe v
variable {W : Type v}

-- Cardinal bounds and attainment for the two extrema in the definitions.
private lemma finite_edge_bound {G : SimpleGraph W} (A : G.Subgraph) (hf : A.verts.Finite) :
    A.edgeSet.Finite ∧ A.edgeSet.ncard ≤ A.verts.ncard * A.verts.ncard := by
  let P := A.verts ×ˢ A.verts
  let toEdge (p : W × W) := s(p.1, p.2)
  have hp : P.Finite := hf.prod hf
  have hi : (toEdge '' P).Finite := hp.image _
  have hin : A.edgeSet ⊆ toEdge '' P := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      exact ⟨(x, y), ⟨A.edge_vert he, A.edge_vert (A.adj_symm he)⟩, rfl⟩
  refine ⟨hi.subset hin, le_trans (Set.ncard_le_ncard hin hi) ?_⟩
  exact (Set.ncard_image_le hp).trans Set.ncard_prod.le

private lemma all_edges_admissible {G : SimpleGraph W} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩, rfl⟩
  intro x y h
  exact False.elim (h.2 h.1)

private lemma bounded_subgraph_distances (G : SimpleGraph W) (n : ℕ) :
    BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  use n * n
  rintro _ ⟨A, hn, hf, rfl⟩
  calc SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard := Nat.sInf_le (all_edges_admissible A)
       _ ≤ A.verts.ncard * A.verts.ncard := (finite_edge_bound A hf).2
       _ = n * n := by rw [hn]

private lemma local_delete {G : SimpleGraph W} {f : ℕ → ℕ}
    (h : ∀ n, SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) (U : Finset W) :
    ∃ E : Finset (Sym2 W), E.card ≤ f U.card ∧
      ((G.deleteEdges (E : Set (Sym2 W))).induce (U : Set W)).Colorable 2 := by
  classical
  let A := (⊤ : G.Subgraph).induce (U : Set W)
  have hf : A.verts.Finite := U.finite_toSet
  have hn : A.verts.ncard = U.card := Set.ncard_coe_finset _
  have hmem : SimpleGraph.minEdgeDistToBipartite A ∈
      SimpleGraph.subgraphEdgeDistsToBipartite G U.card := ⟨A, hn, hf, rfl⟩
  have hm : SimpleGraph.minEdgeDistToBipartite A ≤ f U.card :=
    (le_csSup (bounded_subgraph_distances G _) hmem).trans (h _)
  obtain ⟨E, hEA, ⟨c⟩, hc⟩ := Nat.sInf_mem ⟨_, all_edges_admissible A⟩
  have hE : E.Finite := (finite_edge_bound A hf).1.subset hEA
  refine ⟨hE.toFinset, ?_, ?_⟩
  · rw [← E.ncard_eq_toFinset_card hE, hc]
    exact hm
  · rw [Set.Finite.coe_toFinset]
    refine ⟨SimpleGraph.Coloring.mk (fun x => c ⟨x.val, x.property⟩) ?_⟩
    intro x y hxy
    have hxy' := (SimpleGraph.deleteEdges_adj (G := G) (v := x.val) (w := y.val)).mp hxy
    exact c.valid ⟨⟨x.property, y.property, hxy'.1⟩, hxy'.2⟩

-- For any prescribed observation windows B(i), there is a function tending to
-- infinity whose value is at most i throughout the ith window.
private lemma slow_function (B : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ i n, n ≤ B i → f n ≤ i := by
  classical
  let f n := sInf {t : ℕ | n ≤ max t (B t)}
  refine ⟨f, tendsto_atTop_atTop.mpr ?_, fun i n hn => ?_⟩
  · intro b
    let M := (Finset.range b).sup (fun t => max t (B t))
    refine ⟨M+1, fun n hn => ?_⟩
    by_contra! hlt
    have hf : n ≤ max (f n) (B (f n)) := Nat.sInf_mem
      (s := {t : ℕ | n ≤ max t (B t)}) ⟨n, (le_max_left n (B n) : n ≤ max n (B n))⟩
    have hM : max (f n) (B (f n)) ≤ M :=
      Finset.le_sup (f := fun t => max t (B t)) (Finset.mem_range.mpr hlt)
    omega
  · exact Nat.sInf_le (hn.trans (le_max_right _ _))

end Erdos74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  let L (i : ℕ) := 100 * (i+2)^4
  obtain ⟨f, hf, hslow⟩ := Erdos74.slow_function (fun i => (L i + 2)^(i+1))
  obtain ⟨V, G, hχ, hdist⟩ := h f hf
  have hex (i : ℕ) := E74.globalDelete G i (L i) (by
    intro U hU
    obtain ⟨E, hE, hb⟩ := Erdos74.local_delete hdist U
    exact ⟨E, hE.trans (hslow i _ hU), hb⟩)
  choose F hF hwalk using hex
  have hc := (E74.layerColorable G F hF hwalk).chromaticNumber_le
  simpa [hχ] using hc
