import FormalConjecturesUtil
import Submission.Finite
import Submission.Obstruction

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

/- Bridges to the intrinsic finite invariant. -/

/-- Deleting every edge gives a bipartite graph, even for an infinite subgraph. -/
lemma SimpleGraph.delete_all_edges_isBipartite {G : SimpleGraph V} (A : G.Subgraph) :
    (A.deleteEdges A.edgeSet).coe.IsBipartite := by
  refine ⟨Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
  intro v w h
  exact (h.2 (Subgraph.mem_edgeSet.mpr h.1)).elim

lemma SimpleGraph.edgeDistancesToBipartite_nonempty {G : SimpleGraph V}
    (A : G.Subgraph) : (SimpleGraph.edgeDistancesToBipartite A).Nonempty :=
  ⟨A.edgeSet.ncard, A.edgeSet, Set.Subset.rfl,
    SimpleGraph.delete_all_edges_isBipartite A, rfl⟩

/-- The minimum in the original definition is attained by an actual deletion set. -/
lemma SimpleGraph.minEdgeDistToBipartite_mem {G : SimpleGraph V} (A : G.Subgraph) :
    SimpleGraph.minEdgeDistToBipartite A ∈ SimpleGraph.edgeDistancesToBipartite A :=
  Nat.sInf_mem (SimpleGraph.edgeDistancesToBipartite_nonempty A)

lemma SimpleGraph.minEdgeDistToBipartite_le_edges {G : SimpleGraph V}
    (A : G.Subgraph) : SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard := by
  exact Nat.sInf_le ⟨A.edgeSet, Set.Subset.rfl,
    SimpleGraph.delete_all_edges_isBipartite A, rfl⟩

lemma SimpleGraph.subgraph_edgeSet_finite {G : SimpleGraph V} (A : G.Subgraph)
    (hA : A.verts.Finite) : A.edgeSet.Finite := by
  let := hA.fintype
  rw [← A.image_coe_edgeSet_coe]
  exact (Set.toFinite _).image _

/-- A coarse bound suffices to justify use of the outer natural-number supremum. -/
lemma SimpleGraph.subgraph_edgeSet_ncard_le_sq {G : SimpleGraph V} (A : G.Subgraph)
    (hA : A.verts.Finite) : A.edgeSet.ncard ≤ A.verts.ncard ^ 2 := by
  have hsub : A.edgeSet ⊆ Sym2.mk.uncurry '' (A.verts ×ˢ A.verts) := by
    intro e he
    induction e using Sym2.ind with
    | h a b => exact ⟨(a, b), ⟨A.edge_vert he, A.edge_vert he.symm⟩, rfl⟩
  calc
    A.edgeSet.ncard ≤ (Sym2.mk.uncurry '' (A.verts ×ˢ A.verts)).ncard :=
      Set.ncard_le_ncard hsub ((hA.prod hA).image _)
    _ ≤ (A.verts ×ˢ A.verts).ncard := Set.ncard_image_le (hA.prod hA)
    _ = A.verts.ncard ^ 2 := by rw [Set.ncard_prod, pow_two]

lemma SimpleGraph.subgraphEdgeDistsToBipartite_bddAbove (G : SimpleGraph V) (n : ℕ) :
    BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n ^ 2, ?_⟩
  rintro d ⟨A, hn, hA, rfl⟩
  exact (SimpleGraph.minEdgeDistToBipartite_le_edges A).trans
    (by simpa only [hn] using SimpleGraph.subgraph_edgeSet_ncard_le_sq A hA)

lemma SimpleGraph.minEdgeDistToBipartite_le_max {G : SimpleGraph V}
    (A : G.Subgraph) (hA : A.verts.Finite) :
    SimpleGraph.minEdgeDistToBipartite A ≤
      G.maxSubgraphEdgeDistToBipartite A.verts.ncard :=
  le_csSup (SimpleGraph.subgraphEdgeDistsToBipartite_bddAbove G A.verts.ncard)
    ⟨A, rfl, hA, rfl⟩

/-- A proper binary coloring after optimal deletion bounds the intrinsic invariant.
The map on unordered pairs is injective, so no ambient deleted edges are undercounted. -/
lemma tau_coe_le_minEdgeDistToBipartite {G : SimpleGraph V} (A : G.Subgraph)
    [Finite A.verts] : E74.tau A.coe ≤ SimpleGraph.minEdgeDistToBipartite A := by
  classical
  obtain ⟨E, hE, ⟨c⟩, hcard⟩ := SimpleGraph.minEdgeDistToBipartite_mem A
  have hEfin : E.Finite :=
    (SimpleGraph.subgraph_edgeSet_finite A (Set.toFinite _)).subset hE
  have hbad : ∀ e ∈ (↑(E74.badEdges A.coe c) : Set (Sym2 A.verts)),
      Sym2.map (Subtype.val : A.verts → V) e ∈ E := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨hxy, hc⟩ := (E74.mem_badEdges A.coe c x y).mp he
      by_contra hnot
      exact c.valid ⟨hxy, hnot⟩ hc
  have hle : (E74.badEdges A.coe c).card ≤ E.ncard := by
    simpa only [Set.ncard_coe_finset] using
      Set.ncard_le_ncard_of_injOn (Sym2.map (Subtype.val : A.verts → V)) hbad
        (Sym2.map.injective Subtype.val_injective).injOn hEfin
  exact ((E74.tau_le_of_cut A.coe c).trans hle).trans_eq hcard

/-- In particular, every finite induced graph is bounded by the original maximum. -/
lemma tau_induce_le_maxSubgraphEdgeDistToBipartite (G : SimpleGraph V)
    (S : Set V) [Finite S] :
    E74.tau (G.induce S) ≤ G.maxSubgraphEdgeDistToBipartite S.ncard := by
  rw [SimpleGraph.induce_eq_coe_induce_top]
  let : Finite ((⊤ : G.Subgraph).induce S).verts := ‹Finite S›
  exact (tau_coe_le_minEdgeDistToBipartite ((⊤ : G.Subgraph).induce S)).trans
    (SimpleGraph.minEdgeDistToBipartite_le_max _ (Set.toFinite _))

/-- The original pointwise bound controls the at-most-size profile of any finite
graph embedded in the ambient graph. Monotonicity handles the difference in size conventions. -/
lemma profile_le_of_maxSubgraphEdgeDistToBipartite_le {W : Type*} [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (i : H →g G) (hi : Function.Injective i)
    {f : ℕ → ℕ} (hf : Monotone f)
    (hG : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) :
    ∀ n, E74.profile H n ≤ f n := by
  intro n
  apply (E74.profile_le_iff H n (f n)).mpr
  intro S hS
  let T : Set V := i '' (↑S : Set W)
  have hT : T.Finite := S.finite_toSet.image i
  let := hT.fintype
  have hmap : Set.MapsTo i (↑S : Set W) T := fun x hx => ⟨x, hx, rfl⟩
  have hcard : T.ncard = S.card := by
    exact (Set.ncard_image_of_injective (↑S : Set W) hi).trans (Set.ncard_coe_finset S)
  calc
    E74.tau (H.induce (↑S : Set W)) ≤ E74.tau (G.induce T) :=
      E74.tau_mono_of_injective_hom (SimpleGraph.induceHom i hmap)
        (SimpleGraph.induceHom_injective i hmap hi.injOn)
    _ ≤ G.maxSubgraphEdgeDistToBipartite T.ncard :=
      tau_induce_le_maxSubgraphEdgeDistToBipartite G T
    _ ≤ f T.ncard := hG _
    _ ≤ f n := hf (hcard ▸ hS)

/-- A finite obstruction with a monotone divergent bound disproves precisely the
original universally quantified statement, by finite-coloring compactness. -/
theorem disproof_of_obstruction
    (hobs : ∃ f : ℕ → ℕ, Monotone f ∧ Tendsto f atTop atTop ∧
      ∀ (W : Type u) [Finite W] (H : SimpleGraph W),
        (∀ n, E74.profile H n ≤ f n) → H.Colorable 3) :
    ¬ (∀ f : ℕ → ℕ, Tendsto f atTop atTop →
      (∃ (V : Type u) (G : SimpleGraph V), G.chromaticNumber = ⊤ ∧
        ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n)) := by
  classical
  obtain ⟨f, hf, hlim, hobs⟩ := hobs
  intro h
  obtain ⟨V, G, hchrom, hG⟩ := h f hlim
  have hcolor : G.Colorable 3 :=
    SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom (fun A hA => by
      let := hA.fintype
      exact (hobs A.verts A.coe
        (profile_le_of_maxSubgraphEdgeDistToBipartite_le A.hom
          Subgraph.hom_injective hf hG)).some)
  exact (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨3, hcolor⟩) hchrom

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
  exact Erdos74.disproof_of_obstruction E74.exists_obstruction
