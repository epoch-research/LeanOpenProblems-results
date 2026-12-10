import FormalConjecturesUtil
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

namespace Erdos74.Obstruction

open Erdos74.SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

theorem delete_all_dist (A : G.Subgraph) : A.edgeSet.ncard ∈ edgeDistancesToBipartite A := by
  use A.edgeSet, Set.Subset.rfl
  refine ⟨?_, rfl⟩
  exact ⟨_root_.SimpleGraph.Coloring.mk (fun _ => 0) (by
    intro u v h
    exact (h.2 h.1).elim)⟩

theorem edgeSetFinite (A : G.Subgraph) (hA : A.verts.Finite) : A.edgeSet.Finite := by
  classical
  let : Fintype A.verts := hA.fintype
  rw [← A.image_coe_edgeSet_coe]
  exact (Set.toFinite _).image _

theorem edgeSetBound (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet.ncard ≤ A.verts.ncard.choose 2 := by
  classical
  let : Fintype A.verts := hA.fintype
  rw [← A.image_coe_edgeSet_coe]
  apply (Set.ncard_image_le (s := A.coe.edgeSet) (f := Sym2.map (Subtype.val : A.verts → V))).trans
  simpa only [← Set.fintypeCard_eq_ncard, ← _root_.SimpleGraph.edgeFinset_card] using
    (_root_.SimpleGraph.card_edgeFinset_le_card_choose_two (G := A.coe))

theorem subgraphDistsBound (G : SimpleGraph V) (n : ℕ) :
    BddAbove (subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n.choose 2, ?_⟩
  rintro _ ⟨A, hsize, hfinite, rfl⟩
  exact (Nat.sInf_le (delete_all_dist A)).trans (hsize ▸ edgeSetBound A hfinite)

/-- Extract an actual deletion set from the bound on the supremum of the
minimum deletion numbers. -/
lemma bounded_deletions (G : SimpleGraph V) (n k : ℕ)
    (h : maxSubgraphEdgeDistToBipartite G n ≤ k)
    (A : G.Subgraph) (hs : A.verts.ncard = n) (hf : A.verts.Finite) :
    ∃ E ⊆ A.edgeSet, E.ncard ≤ k ∧ (A.deleteEdges E).coe.IsBipartite := by
  have hmem : minEdgeDistToBipartite A ∈ subgraphEdgeDistsToBipartite G n := ⟨A, hs, hf, rfl⟩
  obtain ⟨E, hE, hb, he⟩ := Nat.sInf_mem ⟨_, delete_all_dist A⟩
  exact ⟨E, hE, he ▸ (le_csSup (subgraphDistsBound G n) hmem).trans h, hb⟩

/-- A small deletion budget on small subgraphs gives a global transversal for
short odd closed walks. Otherwise their edge sets have a bounded certificate,
which would contradict the budget on the subgraph induced by its endpoints. -/
theorem short_transversal (G : SimpleGraph V) (L t : ℕ) (f : ℕ → ℕ)
    (hG : ∀ n, maxSubgraphEdgeDistToBipartite G n ≤ f n)
    (hsmall : ∀ n ≤ treeBound L t * 2, f n ≤ t) :
    ∃ D : Finset (Sym2 V), D.card ≤ t ∧ NoShort (G.deleteEdges D) L := by
  classical
  let F : Set (Finset (Sym2 V)) := {s | ∃ (u : V) (w : G.Walk u u),
      w.edges.toFinset = s ∧ w.length ≤ L ∧ ¬Even w.length}
  have hL : ∀ a ∈ F, a.card ≤ L := by
    rintro _ ⟨u,w,rfl,hw,-⟩
    exact (List.toFinset_card_le w.edges).trans (by simpa using hw)
  by_contra! hb
  have h (E : Finset (Sym2 V)) (hE : E.card ≤ t) : ∃ a ∈ F, Disjoint a E := by
    have hn := hb E hE
    unfold NoShort at hn
    push Not at hn
    obtain ⟨u,w,hs,ho⟩ := hn
    refine ⟨w.edges.toFinset, ⟨u,w.mapLe (G.deleteEdges_le E), ?_, ?_, ?_⟩, ?_⟩
    · simp only [Walk.edges_mapLe_eq_edges]
    · simpa only [Walk.length_mapLe] using hs
    · simpa only [Walk.length_mapLe] using ho
    · rw [Finset.disjoint_left]
      intro e he
      have := w.edges_subset_edgeSet (List.mem_toFinset.mp he)
      rw [edgeSet_deleteEdges] at this
      exact this.2
  obtain ⟨C,hC,hC'⟩ := finite_hitting_witness L t F hL h
  let S := ends C
  let A := (⊤ : G.Subgraph).induce (S : Set V)
  have hAS : A.verts.ncard = S.card := Set.ncard_coe_finset _
  have hf := S.finite_toSet
  have hS : S.card ≤ treeBound L t * 2 := (ends_card C).trans (Nat.mul_le_mul_right _ hC)
  obtain ⟨E, hE, hek, hbi⟩ := bounded_deletions G S.card t
    ((hG _).trans (hsmall _ hS)) A hAS hf
  have hEf := (edgeSetFinite A hf).subset hE
  obtain ⟨s,⟨u,w,rfl,hw,hodd⟩,hs,hd⟩ := hC' hEf.toFinset (by rwa [← Set.ncard_eq_toFinset_card E hEf])
  let A' := A.deleteEdges E
  have hB : A'.spanningCoe.IsBipartite := by
    rw [← A'.spanningCoe_coe]
    exact Colorable.map (Function.Embedding.subtype _) hbi
  have hwalk : ∀ e ∈ w.edges, e ∈ A'.spanningCoe.edgeSet := by
    intro e he
    have hGedge := w.edges_subset_edgeSet he
    have hCe := hs (List.mem_toFinset.mpr he)
    have hEe := Finset.disjoint_left.mp hd (List.mem_toFinset.mpr he)
    induction e using Sym2.ind with | h a b =>
      exact ⟨⟨ends_mem hCe (Sym2.mem_mk_left ..), ends_mem hCe (Sym2.mem_mk_right ..), hGedge⟩,
        fun hmem => hEe (hEf.mem_toFinset.mpr hmem)⟩
  have hn := two_colorable_iff_forall_loop_even.mp hB u (w.transfer _ hwalk)
  exact hodd (by simpa only [Walk.length_transfer] using hn)

theorem slow_forces_four {V : Type*} (G : SimpleGraph V)
    (hG : ∀ n, maxSubgraphEdgeDistToBipartite G n ≤ slow n) : G.Colorable 4 := by
  classical
  choose E hE hN using fun i => short_transversal G (stepL i) i slow hG (slow_le i)
  exact four_of_transversals G E hE hN

end Erdos74.Obstruction

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨V, G, hχ, hG⟩ := h Erdos74.Obstruction.slow Erdos74.Obstruction.slow_tendsto
  exact (chromaticNumber_ne_top_iff_exists.mpr ⟨4, Erdos74.Obstruction.slow_forces_four G hG⟩) hχ
