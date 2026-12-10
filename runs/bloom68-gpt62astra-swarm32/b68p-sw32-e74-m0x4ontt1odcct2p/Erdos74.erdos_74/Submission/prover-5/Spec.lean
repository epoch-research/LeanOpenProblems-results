import FormalConjecturesUtil
import Submission.Transversal
import Submission.Annuli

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


namespace Erdos74.Disproof

variable {V : Type*} {G : SimpleGraph V}

/-- A finite-vertex subgraph has at most its order squared many edges. -/
private theorem finite_edges_bound (A : G.Subgraph) (h : A.verts.Finite) :
    A.edgeSet.Finite ∧ A.edgeSet.ncard ≤ A.verts.ncard ^ 2 := by
  let e := fun p : V × V => s(p.1, p.2)
  have hsub : A.edgeSet ⊆ e '' (A.verts ×ˢ A.verts) := by
    intro z hz
    induction z using Sym2.ind with
    | _ x y => exact ⟨(x,y), ⟨A.edge_vert hz, A.edge_vert (A.symm.symm _ _ hz)⟩, rfl⟩
  exact ⟨((h.prod h).image e).subset hsub,
    (Set.ncard_le_ncard hsub ((h.prod h).image e)).trans <|
      (Set.ncard_image_le (f := e) (h.prod h)).trans_eq (by rw [Set.ncard_prod, pow_two])⟩

/-- Deleting all edges is always an allowed witness. -/
private theorem drop_all_mem (A : G.Subgraph) : A.edgeSet.ncard ∈ Erdos74.SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ?_, rfl⟩
  use fun _ => (0 : Fin 2)
  rintro x y ⟨he, hn⟩
  exact (hn he).elim

private theorem bdd_subgraph_dists (G : SimpleGraph V) (n : ℕ) : BddAbove (Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n^2, ?_⟩
  rintro b ⟨A, hA, hfin, rfl⟩
  exact (Nat.sInf_le (drop_all_mem A)).trans <| (finite_edges_bound A hfin).2.trans_eq (by rw [hA])

/-- Translate the extrema used in the statement into a deletion set on a prescribed finite induced subgraph. -/
theorem local5 (G : SimpleGraph V) (S : Finset V) :
    ∃ E : Finset (Sym2 V), E.card ≤ Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G S.card ∧
      ((G.deleteEdges (↑E : Set (Sym2 V))).induce (↑S : Set V)).IsBipartite := by
  classical
  let A := (⊤ : G.Subgraph).induce (↑S : Set V)
  have ha : Erdos74.SimpleGraph.minEdgeDistToBipartite A ∈ Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G S.card :=
    ⟨A, Set.ncard_coe_finset S, S.finite_toSet, rfl⟩
  have ham := le_csSup (bdd_subgraph_dists G S.card) ha
  have hx := Nat.sInf_mem (s := Erdos74.SimpleGraph.edgeDistancesToBipartite A) ⟨_, drop_all_mem A⟩
  obtain ⟨E, hE, hb, hcard⟩ := hx
  have hf := (finite_edges_bound A S.finite_toSet).1.subset hE
  refine ⟨hf.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card E hf, hcard]
    exact ham
  · rw [hf.coe_toFinset]
    apply Colorable.of_hom _ hb
    refine ⟨fun x => ⟨x.val,x.property⟩, ?_⟩
    intro x y hxy
    rcases deleteEdges_adj.mp hxy with ⟨h,n⟩
    exact ⟨⟨x.property, y.property, h⟩, n⟩
end Erdos74.Disproof
namespace Erdos74.Disproof
/-- Invert an arbitrary sequence of finite test sizes into a slowly diverging budget. -/
private theorem exists_slow_schedule (B : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ i n, n ≤ B i → f n ≤ i := by
  classical
  have h : ∀ n : ℕ, ∃ i, n ≤ max i (B i) := fun n => ⟨n, le_max_left _ _⟩
  let f : ℕ → ℕ := fun n => Nat.find (h n)
  refine ⟨f, tendsto_atTop_atTop.mpr ?_, ?_⟩
  · intro k
    let M := (Finset.range k).sup (fun i => max i (B i))
    refine ⟨M + 1, fun n hn => ?_⟩
    by_contra! hlt
    have hle : max (f n) (B (f n)) ≤ M :=
      Finset.le_sup (f := fun i => max i (B i)) (Finset.mem_range.mpr hlt)
    have hspec : n ≤ max (f n) (B (f n)) := Nat.find_spec (h n)
    omega
  · intro i n hn
    exact Nat.find_min' (h n) (hn.trans (le_max_right i (B i)))
end Erdos74.Disproof

open Erdos74.Disproof in
theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  classical
  intro h
  let B (i : ℕ) := witnessBound (stage i) (stage i + 1) i
  obtain ⟨f, hf, hbudget⟩ := exists_slow_schedule B
  obtain ⟨V, G, hinf, hloc⟩ := h f hf
  have cut (i : ℕ) := global_short_deletions G i (stage i) (by
    intro S hS
    obtain ⟨E, hE, hb⟩ := local5 G S
    exact ⟨E, ((hE.trans (hloc _)).trans (hbudget i S.card hS)), hb⟩)
  choose E hE heven using cut
  have hc := colorable_of_short_deletions G E hE heven
  exact (chromaticNumber_ne_top_iff_exists.mpr ⟨4, hc⟩) hinf
