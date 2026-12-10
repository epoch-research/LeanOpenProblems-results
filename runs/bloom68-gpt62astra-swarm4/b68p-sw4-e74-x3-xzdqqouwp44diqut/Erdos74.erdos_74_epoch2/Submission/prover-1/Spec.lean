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

open SimpleGraph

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

/-- A divergent bound that stays below each prescribed error budget throughout the
corresponding finite range of test sizes. -/
private theorem exists_slow (B : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ k n, n ≤ B k → f n ≤ k := by
  classical
  let t k := k + B k
  have ex (n : ℕ) : ∃ k, n ≤ t k := ⟨n, Nat.le_add_right _ _⟩
  let f n := Nat.find (ex n)
  refine ⟨f, tendsto_atTop.2 (fun k ↦ ?_), fun k n h ↦ Nat.find_min' (ex n) ?_⟩
  · let M := (Finset.range k).sup t
    filter_upwards [eventually_ge_atTop (M+1)] with n hn
    by_contra! hk
    have ha : n ≤ t (f n) := Nat.find_spec (ex n)
    have hb : t (f n) ≤ M := Finset.le_sup (Finset.mem_range.mpr hk)
    omega
  · exact h.trans (Nat.le_add_left ..)

private theorem colorable_of_all_finite_colorable {G : SimpleGraph V}
    (hG : ∀ S : Finset V, ∃ c : S → Fin 2 × Fin 2, ∀ x y : S, G.Adj x y → c x ≠ c y) :
    G.chromaticNumber ≠ ⊤ := by
  classical
  choose c hc using hG
  obtain ⟨χ, hχ⟩ := Finset.rado_selection_subtype (β := fun _ : V ↦ Fin 2 × Fin 2) c
  have hp {x y : V} (hxy : G.Adj x y) : χ x ≠ χ y := by
    let S : Finset V := {x,y}
    let a : S := ⟨x, by simp [S]⟩
    let b : S := ⟨y, by simp [S]⟩
    obtain ⟨t, hst, h⟩ := hχ S
    change χ a ≠ χ b
    rw [h a, h b]
    exact hc _ _ _ hxy
  let C : G.Coloring (Fin 2 × Fin 2) := Coloring.mk χ hp
  exact chromaticNumber_ne_top_iff_exists.mpr ⟨_, C.colorable⟩

private theorem no_infinite_example : ¬ (∀ f : ℕ → ℕ, Tendsto f atTop atTop →
    ∃ (W : Type u) (G : SimpleGraph W), G.chromaticNumber = ⊤ ∧
      ∀ n, SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) := by
  classical
  let B k := Cert.bound (2*(k+1)) (Patch.rad (k+1)) k
  obtain ⟨f, hf, hs⟩ := exists_slow B
  intro hall
  obtain ⟨W, G, htop, hdist⟩ := hall f hf
  apply colorable_of_all_finite_colorable (G := G) _ htop
  intro S
  let H := G.induce (↑S : Set W)
  let g : H ↪g G := Embedding.induce _
  apply Patch.fourColor H
  intro k U hU
  apply Cert.CheapOn.pullback g.toHom g.injective
  apply cheapOn_of_max
  exact (hdist _).trans (hs k _ (Finset.card_image_le.trans hU))

end Erdos74


theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  exact Erdos74.no_infinite_example
