import FormalConjecturesUtil
import Submission.FiniteObstruction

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

namespace Obstruction

/- We pass from the maximum-of-minima bound to binary colorings of finite edge
sets. A sufficiently slow-growing bound then implies the `SmallCuts` hypothesis
of the four-coloring result. -/

variable {G : _root_.SimpleGraph V}

lemma delete_all (A : G.Subgraph) : (A.deleteEdges A.edgeSet).coe.IsBipartite := by
  refine ⟨_root_.SimpleGraph.Coloring.mk (fun _ ↦ (0 : Fin 2)) ?_⟩
  intro u v hadj
  exact (hadj.2 hadj.1).elim

lemma dists_nonempty (A : G.Subgraph) : (SimpleGraph.edgeDistancesToBipartite A).Nonempty :=
  ⟨_, A.edgeSet, Set.Subset.rfl, delete_all A, rfl⟩

lemma min_le_ncard (A : G.Subgraph) : SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard :=
  Nat.sInf_le ⟨A.edgeSet, Set.Subset.rfl, delete_all A, rfl⟩

lemma ncard_edges_bound (A : G.Subgraph) (h : A.verts.Finite) :
    A.edgeSet.ncard ≤ A.verts.ncard.choose 2 := by
  classical
  let _ : Fintype A.verts := h.fintype
  calc A.edgeSet.ncard = (Sym2.map (Subtype.val : A.verts → V) '' A.coe.edgeSet).ncard :=
         congrArg Set.ncard A.image_coe_edgeSet_coe.symm
     _ ≤ A.coe.edgeSet.ncard := Set.ncard_image_le (Set.toFinite _)
     _ = A.coe.edgeFinset.card := Set.ncard_eq_toFinset_card' _
     _ ≤ (Fintype.card A.verts).choose 2 := _root_.SimpleGraph.card_edgeFinset_le_card_choose_two
     _ = A.verts.ncard.choose 2 := by rw [Set.fintypeCard_eq_ncard]

lemma max_bounds (n : ℕ) : BddAbove (G.subgraphEdgeDistsToBipartite n) := by
  refine ⟨n.choose 2, ?_⟩
  rintro a ⟨A, hn, hfin, rfl⟩
  exact hn ▸ (min_le_ncard A).trans (ncard_edges_bound A hfin)

lemma min_le_max (A : G.Subgraph) (hfin : A.verts.Finite) :
    SimpleGraph.minEdgeDistToBipartite A ≤ G.maxSubgraphEdgeDistToBipartite A.verts.ncard :=
  le_csSup (max_bounds _) ⟨A, rfl, hfin, rfl⟩

lemma finiteCut_of_max (f : ℕ → ℕ) (hf : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n)
    (S : Finset V) : ∃ (c : V → Fin 2) (E : Finset (Sym2 V)), E.card ≤ f S.card ∧
      ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → s(v,w) ∉ E → c v ≠ c w := by
  classical
  let A := (⊤ : G.Subgraph).induce (S : Set V)
  have hfin : A.verts.Finite := S.finite_toSet
  have hn : A.verts.ncard = S.card := Set.ncard_coe_finset _
  obtain ⟨E, hE, ⟨col⟩, heq⟩ := Nat.sInf_mem (dists_nonempty A)
  have hsize : E.ncard ≤ f S.card := by
    rw [heq, ← hn]; exact (min_le_max A hfin).trans (hf _)
  let _ : Fintype A.verts := hfin.fintype
  have hFE : E.Finite := by
    apply Set.Finite.subset _ hE
    rw [← A.image_coe_edgeSet_coe]; exact (Set.toFinite A.coe.edgeSet).image _
  refine ⟨fun v ↦ if h : v ∈ S then col ⟨v, h⟩ else 0, hFE.toFinset, ?_, ?_⟩
  · simpa [← Set.ncard_eq_toFinset_card E hFE] using hsize
  · intro v hv w hw hG he
    simp only [dif_pos hv, dif_pos hw]
    exact col.valid (show (A.deleteEdges E).Adj v w from
      ⟨⟨hv, hw, hG⟩, fun h ↦ he (hFE.mem_toFinset.2 h)⟩)

lemma colorable_of_cut4 (h : ∀ S : Finset V, ∃ c : V → Bool × Bool,
    ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → c v ≠ c w) : G.Colorable 4 := by
  classical
  have hcol : Nonempty (G.Coloring (Bool × Bool)) :=
    _root_.SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom fun A hA ↦
      _root_.SimpleGraph.Coloring.mk (fun v ↦ (h hA.toFinset).choose v.1) fun {v w} hvw ↦
        (h hA.toFinset).choose_spec _ (hA.mem_toFinset.2 v.2) _ (hA.mem_toFinset.2 w.2)
          (A.adj_sub hvw)
  simpa using hcol.some.colorable

/-- A divergent bound that stays at most `k` on inputs up to `B k`. -/
def slow (B : ℕ → ℕ) (n : ℕ) : ℕ := Nat.find (show ∃ k, n ≤ B k + k from ⟨n, by omega⟩)

lemma slow_bound {B : ℕ → ℕ} {n k : ℕ} (h : n ≤ B k) : slow B n ≤ k :=
  Nat.find_min' _ (by omega : n ≤ B k + k)

lemma slow_tendsto (B : ℕ → ℕ) : Tendsto (slow B) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  refine ⟨(Finset.range b).sup (fun i ↦ B i+i) + 1, fun n hn ↦ ?_⟩
  by_contra! h
  have h1 := Finset.le_sup (f := fun i ↦ B i+i) (Finset.mem_range.mpr h)
  have h2 : n ≤ B (slow B n) + slow B n := by
    unfold slow; exact Nat.find_spec (p := fun j ↦ n ≤ B j+j) _
  omega

open E74Finite

/-- For this particular divergent bound, every graph satisfying it is four-colorable. -/
theorem obstruction (V : Type u) (G : _root_.SimpleGraph V)
    (hf : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ slow budget n) : G.Colorable 4 := by
  classical
  apply colorable_of_cut4
  intro S
  let E : Edges V := S.sym2.filter (· ∈ G.edgeSet)
  have hE : SmallCuts E := by
    intro t W hW hcard
    obtain ⟨c, D, cc, hc⟩ := finiteCut_of_max (slow budget) hf (ends W)
    let e : Fin 2 ↪ Bool :=
      (Fintype.equivOfCardEq (show Fintype.card (Fin 2) = Fintype.card Bool by decide)).toEmbedding
    refine ⟨fun v ↦ e (c v), D, cc.trans (slow_bound hcard), ?_⟩
    intro u v he
    obtain ⟨hew, hn⟩ := Finset.mem_sdiff.mp he
    exact e.injective.ne (hc u (fst_mem_ends hew) v (snd_mem_ends hew)
        ((Finset.mem_filter.mp (hW hew)).2) hn)
  obtain ⟨c, hc⟩ := four_of_smallCuts E hE
  exact ⟨c, fun u hu v hv he ↦
    hc u v (Finset.mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨hu, hv⟩, he⟩)⟩

end Obstruction

end Erdos74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro H
  obtain ⟨V, G, ht, hf⟩ := H (Obstruction.slow E74Finite.budget) (Obstruction.slow_tendsto _)
  exact (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨4, Obstruction.obstruction V G hf⟩) ht
