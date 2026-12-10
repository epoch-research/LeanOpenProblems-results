import FormalConjecturesUtil
import Submission.Kernel24
import Submission.Layers24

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
open SimpleGraph Erdos74
variable {V : Type*}

private theorem bipDelEdges_all {G : SimpleGraph V} (A : G.Subgraph) :
    (A.deleteEdges A.edgeSet).coe.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩
  intro x y h
  exact False.elim (h.2 h.1)

private theorem finite_card_edges_local {G : SimpleGraph V} (A : G.Subgraph)
    (hA : A.verts.Finite) : A.edgeSet.Finite ∧ A.edgeSet.ncard ≤ A.verts.ncard^2 := by
  let g : V × V → Sym2 V := fun p => s(p.1, p.2)
  have hsub : A.edgeSet ⊆ g '' (A.verts ×ˢ A.verts) := by
    rintro e
    induction e using Sym2.ind with | h x y =>
      intro he
      exact ⟨(x,y), ⟨A.edge_vert he, A.edge_vert (A.adj_symm he)⟩, rfl⟩
  have hfin := hA.prod hA
  exact ⟨(hfin.image g).subset hsub,
    (Set.ncard_le_ncard hsub (hfin.image g)).trans <| (Set.ncard_image_le hfin).trans <| by
      simp [Set.ncard_prod, pow_two]⟩

theorem local_deletions (G : SimpleGraph V) (f : ℕ → ℕ)
    (h : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) (S : Finset V) :
    ∃ E : Finset (Sym2 V), E.card ≤ f S.card ∧
      ((G.deleteEdges (E : Set (Sym2 V))).induce (S : Set V)).IsBipartite := by
  classical
  let A := (⊤ : G.Subgraph).induce (S : Set V)
  have hv : A.verts.ncard = S.card := Set.ncard_coe_finset S
  have hA : A.verts.Finite := S.finite_toSet
  have hfull {B : G.Subgraph} : B.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite B :=
    ⟨B.edgeSet, Set.Subset.rfl, bipDelEdges_all B, rfl⟩
  have hbdd : BddAbove (G.subgraphEdgeDistsToBipartite S.card) := by
    refine ⟨S.card^2, ?_⟩
    rintro k ⟨B, hcard, hfin, rfl⟩
    exact (Nat.sInf_le (hfull (B := B))).trans (hcard ▸ (finite_card_edges_local B hfin).2)
  have hmem : SimpleGraph.minEdgeDistToBipartite A ∈ G.subgraphEdgeDistsToBipartite S.card :=
    ⟨A, hv, hA, rfl⟩
  have hmin := (le_csSup hbdd hmem).trans (h S.card)
  obtain ⟨E, he, hbip, hE⟩ := Nat.sInf_mem (Set.nonempty_of_mem (hfull (B := A)))
  have hfin := (finite_card_edges_local A hA).1.subset he
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card E hfin, hE]
    exact hmin
  · rw [hfin.coe_toFinset]
    obtain ⟨c⟩ := hbip
    refine ⟨SimpleGraph.Coloring.mk (fun x => c ⟨x.1, x.2⟩) ?_⟩
    intro x y hxy
    change (G.deleteEdges E).Adj x.1 y.1 at hxy
    rw [_root_.SimpleGraph.deleteEdges_adj] at hxy
    exact c.valid (show (A.deleteEdges E).coe.Adj _ _ from ⟨⟨x.2, y.2, hxy.1⟩, hxy.2⟩)

/-- Take the first index whose threshold encompasses the input. -/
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

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74)  := by
  classical
  intro conjecture
  let L (i : ℕ) := 100*(i+2)^4
  obtain ⟨f, hf, hslow⟩ := Erdos74.Disproof.exists_slow_schedule (fun i ↦ (L i+2)^(2*i+4))
  obtain ⟨V, G, htop, hlocal⟩ := conjecture f hf
  have stages (i : ℕ) : ∃ E : Finset (Sym2 V), E.card ≤ i ∧ ∀ x (p : (G.deleteEdges (E : Set (Sym2 V))).Walk x x), p.length ≤ L i → Even p.length := by
    obtain ⟨E, hE, h⟩ := E74Work.local_to_global G i (L i) (by
      intro S hS
      obtain ⟨E, hE, he⟩ := Erdos74.Disproof.local_deletions G f hlocal S
      exact ⟨E, hE.trans (hslow i _ hS), he⟩)
    exact ⟨E, hE, fun x w hw ↦ Nat.not_odd_iff_even.mp (h x w hw)⟩
  choose E hE heven using stages
  exact SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr
    ⟨4, Erdos74.Disproof.color_of_trans E hE heven⟩ htop
