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

end Erdos74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  classical
  -- A slowly increasing inverse to the certificate sizes: f(n) ≤ k whenever n ≤ B(k).
  let B (k : ℕ) := Erdos74.Cert.bound (2*(k+1)) (Erdos74.Patch.rad (k+1)) k
  let M (k : ℕ) := k + B k
  have witness (n : ℕ) : ∃ k, n ≤ M k := ⟨n, Nat.le_add_right ..⟩
  let f (n : ℕ) := Nat.find (witness n)
  have hf : Tendsto f atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ?_
    refine ⟨(Finset.range b).sup M + 1, fun n hn => ?_⟩
    by_contra! h
    have spec : n ≤ M (f n) := Nat.find_spec (witness n)
    have hb := Finset.le_sup (f := M) (Finset.mem_range.mpr h)
    omega
  intro hc
  obtain ⟨V, G, hinf, hG⟩ := hc f hf
  have hcheap (k : ℕ) (U : Finset V) (hU : U.card ≤ B k) : Erdos74.Cert.CheapOn G U k := by
    apply Erdos74.cheapOn_of_max
    exact (hG U.card).trans (Nat.find_min' (witness U.card)
      (m := k) (hU.trans <| Nat.le_add_left ..))
  have hcol (S : Finset V) : ∃ C : S → Fin 2 × Fin 2,
      ∀ x y : S, G.Adj x.val y.val → C x ≠ C y := by
    let H := G.induce (S : Set V)
    let g : H ↪g G := Embedding.induce _
    exact Erdos74.Patch.fourColor H fun k T hT => Erdos74.Cert.CheapOn.pullback g.toHom g.injective
      (hcheap k (T.image g.toHom) (Finset.card_image_le.trans hT))
  -- Compactness now turns the four-colorings of finite restrictions into one global coloring.
  choose C hC using hcol
  obtain ⟨c, h⟩ := Finset.rado_selection_subtype (β := fun _ : V => Fin 2 × Fin 2) C
  let col : G.Coloring (Fin 2 × Fin 2) := Coloring.mk c (by
    intro x y hxy
    let S : Finset V := {x,y}
    have hx : x ∈ S := by simp [S]
    have hy : y ∈ S := by simp [S]
    obtain ⟨T, hST, hD⟩ := h S
    have ex := hD (⟨x,hx⟩ : S); have ey := hD (⟨y,hy⟩ : S)
    exact fun eq => hC T _ _ hxy (ex.symm.trans (eq.trans ey)))
  have hle := col.colorable.chromaticNumber_le
  rw [hinf] at hle
  exact (ENat.natCast_lt_top _).not_ge hle
