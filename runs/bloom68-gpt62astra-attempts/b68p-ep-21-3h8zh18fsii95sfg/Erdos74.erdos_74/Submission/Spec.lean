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

namespace Obstruct74
open Finset SimpleGraph Erdos74 Filter
open scoped Classical
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V}
private def orient : Net (Sym2 V) V := fun e ↦ e.out
private lemma orient_mk (e : Sym2 V) : s((orient e).1, (orient e).2) = e := Quot.out_eq _

private lemma edge_subset (A : G.Subgraph) (h : A.verts.Finite) :
    A.edgeSet ⊆ (↑h.toFinset.sym2 : Set (Sym2 V)) := by
  intro e he
  exact mem_sym2_iff.mpr fun v hv ↦ h.mem_toFinset.mpr (A.mem_verts_of_mem_edge he hv)
private lemma edges_finite (A : G.Subgraph) (h : A.verts.Finite) : A.edgeSet.Finite :=
  h.toFinset.sym2.finite_toSet.subset (edge_subset A h)
private lemma all_mem (A : G.Subgraph) : A.edgeSet.ncard ∈ Erdos74.SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, (fun _ h ↦ h), ⟨Coloring.mk (fun _ ↦ (0 : Fin 2)) ?_⟩,rfl⟩
  intro v w h
  exact (h.2 h.1).elim
private lemma spectrum_bdd (G : SimpleGraph V) (n : ℕ) : BddAbove (G.subgraphEdgeDistsToBipartite n) := by
  refine ⟨(n+1).choose 2, ?_⟩
  rintro _ ⟨A,hn,hA,rfl⟩
  calc
    Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard := Nat.sInf_le (all_mem A)
    _ ≤ ((↑hA.toFinset.sym2 : Set (Sym2 V))).ncard := Set.ncard_le_ncard (edge_subset A hA) hA.toFinset.sym2.finite_toSet
    _ = _ := by rw [Set.ncard_coe_finset, card_sym2, ← Set.ncard_eq_toFinset_card _ hA, hn]

/-- The optimal deletion number of a finite subgraph is attained, and is bounded
by the hypothesis on the supremum. -/
private lemma get_repair (hmax : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ obstruction n)
    (A : G.Subgraph) (hA : A.verts.Finite) : ∃ D : Set (Sym2 V),
    D ⊆ A.edgeSet ∧ (A.deleteEdges D).coe.IsBipartite ∧ D.ncard ≤ obstruction A.verts.ncard := by
  have hx : Erdos74.SimpleGraph.minEdgeDistToBipartite A ∈ G.subgraphEdgeDistsToBipartite A.verts.ncard := ⟨A,rfl,hA,rfl⟩
  have hle := (le_csSup (spectrum_bdd G _) hx).trans (hmax _)
  obtain ⟨D,hD,hb,heq⟩ := Nat.sInf_mem (s := Erdos74.SimpleGraph.edgeDistancesToBipartite A) ⟨_,all_mem A⟩
  exact ⟨D,hD,hb,heq.le.trans hle⟩

/-- Apply the local deletion bound to the subgraph induced by the endpoints of `Z`.
Only deleted edges can be monochromatic in the resulting binary coloring. -/
lemma thin_of_max (hmax : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ obstruction n)
    (E : Finset (Sym2 V)) (hE : ↑E ⊆ G.edgeSet) : Thin orient E := by
  constructor
  · intro e he
    have hh : e ∈ G.edgeSet := hE he
    rw [← orient_mk e] at hh
    exact G.ne_of_adj hh
  intro p hp Z hZ hs
  let W := ends orient Z
  let A := (⊤ : G.Subgraph).induce (↑W : Set V)
  have hA : A.verts.Finite := W.finite_toSet
  obtain ⟨D,hD,⟨C⟩,hnum⟩ := get_repair hmax A hA
  have hDfin := (edges_finite A hA).subset hD
  let c (v : V) : Bool := if h : v ∈ A.verts then finTwoEquiv (C ⟨v,h⟩) else false
  refine ⟨c, ?_⟩
  have hsub : bad orient c Z ⊆ hDfin.toFinset := by
    intro e hbad
    obtain ⟨he,hc⟩ := mem_filter.mp hbad
    have hx : (orient e).1 ∈ A.verts := fst_end orient he
    have hy : (orient e).2 ∈ A.verts := snd_end orient he
    have hge : e ∈ G.edgeSet := hE (hZ he)
    have ha : A.Adj (orient e).1 (orient e).2 :=
      ⟨hx,hy, by rwa [← orient_mk e] at hge⟩
    apply hDfin.mem_toFinset.mpr
    by_contra hn
    have hgood : (A.deleteEdges D).coe.Adj ⟨_,hx⟩ ⟨_,hy⟩ := ⟨ha, by simpa [orient_mk] using hn⟩
    exact C.valid hgood (finTwoEquiv.injective (by simpa [c,hx,hy] using hc))
  have hct := card_le_card hsub
  rw [← Set.ncard_eq_toFinset_card _ hDfin] at hct
  apply (hct.trans hnum).trans_lt (obstruction_lt hp ?_)
  change (W : Set V).ncard ≤ _
  rw [Set.ncard_coe_finset]; exact (card_ends_le ..).trans (by omega)

/-- The finite repair theorem on the edge sets of finite subgraphs gives a global
four-coloring by compactness. -/
lemma four_colorable (hmax : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ obstruction n) : G.Colorable 4 := by
  have col (A : G.Subgraph) (hA : A.verts.Finite) : Nonempty (A.coe.Coloring (Bool × Bool)) := by
    let E := (edges_finite A hA).toFinset
    have hE : (↑E : Set (Sym2 V)) ⊆ G.edgeSet := fun e he ↦ A.edgeSet_subset ((edges_finite A hA).mem_toFinset.mp he)
    obtain ⟨d,hd,_⟩ := palette_induction (N:=orient) (fun _ _ _ hp th hs hh ↦ small_repair hp th hs hh)
      _ E (thin_of_max hmax E hE) (fun _ ↦ false) (le_refl _)
    refine ⟨Coloring.mk (fun v ↦ d v) ?_⟩
    intro x y h
    let e := s((x : V), (y : V))
    have he : e ∈ E := (edges_finite A hA).mem_toFinset.mpr h
    rcases Sym2.eq_iff.mp (orient_mk e) with ⟨h1,h2⟩|⟨h1,h2⟩
    · simpa [h1,h2] using hd e he
    · simpa [h1,h2,ne_comm] using hd e he
  obtain ⟨C⟩ := nonempty_hom_of_forall_finite_subgraph_hom (fun A hA ↦ (col A hA).some)
  simpa using (show G.Coloring (Bool × Bool) from C).colorable

end
end Obstruct74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨V, G, htop, hmax⟩ := h Obstruct74.obstruction Obstruct74.obstruction_tendsto
  exact (chromaticNumber_ne_top_iff_exists.mpr ⟨4, Obstruct74.four_colorable hmax⟩) htop
