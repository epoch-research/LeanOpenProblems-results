import FormalConjecturesUtil
import Submission.Patch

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

/-- Removing every edge is always an available bipartite repair. -/
private theorem allEdges_mem_dist {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ?_, rfl⟩
  refine ⟨Coloring.mk (fun _ ↦ 0) ?_⟩
  intro x y h
  exact False.elim <| h.2 h.1

private theorem edges_bound_dist {G : SimpleGraph V} (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet.Finite ∧ A.edgeSet.ncard ≤ A.verts.ncard * A.verts.ncard := by
  let p : V × V → Sym2 V := fun a ↦ s(a.1,a.2)
  have hs : A.edgeSet ⊆ p '' (A.verts ×ˢ A.verts) := by
    intro e
    induction e using Sym2.ind with
    | h x y =>
      intro h
      have ha : A.Adj x y := h
      exact ⟨(x,y), ⟨ha.fst_mem, ha.snd_mem⟩, rfl⟩
  have hfin := (hA.prod hA).image p
  exact ⟨hfin.subset hs, (Set.ncard_le_ncard hs hfin).trans <|
    (Set.ncard_image_le (f := p) (hA.prod hA)).trans_eq Set.ncard_prod⟩

private theorem distances_bdd {G : SimpleGraph V} (n : ℕ) :
    BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n*n, ?_⟩
  rintro m ⟨A, hn, hA, rfl⟩
  rw [← hn]
  exact (Nat.sInf_le <| allEdges_mem_dist A).trans (edges_bound_dist A hA).2

private theorem cheapOn_of_max {G : SimpleGraph V} (U : Finset V) {k : ℕ}
    (h : SimpleGraph.maxSubgraphEdgeDistToBipartite G U.card ≤ k) : Cert.CheapOn G U k := by
  classical
  let A : G.Subgraph := (⊤ : G.Subgraph).induce (↑U)
  have hA : A.verts.Finite := U.finite_toSet
  have hn : A.verts.ncard = U.card := Set.ncard_coe_finset U
  have hm : SimpleGraph.minEdgeDistToBipartite A ∈ SimpleGraph.subgraphEdgeDistsToBipartite G U.card :=
    ⟨A, hn, hA, rfl⟩
  have hk := (le_csSup (distances_bdd _) hm).trans h
  have hne := Set.nonempty_of_mem <| allEdges_mem_dist A
  obtain ⟨E, hsub, ⟨c⟩, hmin⟩ := Nat.sInf_mem hne
  have hE : E.Finite := (edges_bound_dist A hA).1.subset hsub
  let C : V → Fin 2 := fun x ↦ if h : x ∈ A.verts then c ⟨x, h⟩ else 0
  refine ⟨hE.toFinset, ?_, C, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card E hE, hmin]
    exact hk
  · intro x y hx hy hxy hnot
    change x ∈ A.verts at hx
    change y ∈ A.verts at hy
    simp only [C, dif_pos hx, dif_pos hy]
    apply c.valid
    exact ⟨⟨hx, hy, hxy⟩, fun hh ↦ hnot (hE.mem_toFinset.mpr hh)⟩

private def threshold (k : ℕ) := Cert.bound (2*(k+1)) (Patch.rad (k+1)) k

private theorem feasible (n : ℕ) : ∃ k, n ≤ k + threshold k :=
  ⟨n, Nat.le_add_right ..⟩

/-- The slow inverse of the finite obstruction bound. -/
private noncomputable def slow (n : ℕ) : ℕ := Nat.find (feasible n)

private theorem slow_le {n k : ℕ} (h : n ≤ threshold k) : slow n ≤ k :=
  Nat.find_min' (feasible n) (h.trans (Nat.le_add_left ..))

private theorem slow_tendsto : Tendsto slow atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  let M := (Finset.range b).sup (fun k => k + threshold k)
  refine ⟨M+1, fun n hn => ?_⟩
  by_contra! h
  have hM : slow n + threshold (slow n) ≤ M := Finset.le_sup (f := fun k => k + threshold k) (Finset.mem_range.mpr h)
  have hn' : n ≤ slow n + threshold (slow n) := Nat.find_spec (feasible n)
  omega

private theorem chromaticNumber_ne_top_of_slow (G : SimpleGraph V)
    (hG : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ slow n) : G.chromaticNumber ≠ ⊤ := by
  classical
  have finiteCol (A : G.Subgraph) (hA : A.verts.Finite) : Nonempty (A.coe.Coloring (Fin 2 × Fin 2)) := by
    let _ := hA.fintype
    obtain ⟨c, hc⟩ := Patch.fourColor A.coe (fun k U hU =>
      Cert.CheapOn.pullback A.hom Subgraph.hom_injective
        (cheapOn_of_max (U.image A.hom) ((hG _).trans (slow_le (Finset.card_image_le.trans hU)))))
    exact ⟨Coloring.mk c (fun {v w} hvw => hc v w hvw)⟩
  obtain ⟨c⟩ : Nonempty (G.Coloring (Fin 2 × Fin 2)) :=
    nonempty_hom_of_forall_finite_subgraph_hom (fun A hA => (finiteCol A hA).some)
  apply chromaticNumber_ne_top_iff_exists.mpr
  let e := Fintype.equivFin (Fin 2 × Fin 2)
  exact ⟨_, ⟨Coloring.mk (fun v => e (c v)) (fun h => e.injective.ne (c.valid h))⟩⟩

end Erdos74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨_, G, htop, hG⟩ := h Erdos74.slow Erdos74.slow_tendsto
  exact Erdos74.chromaticNumber_ne_top_of_slow G hG htop
