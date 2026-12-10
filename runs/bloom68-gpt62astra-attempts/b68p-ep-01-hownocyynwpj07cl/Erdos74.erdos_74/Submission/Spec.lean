import FormalConjecturesUtil
import Submission.LocalColoring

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

/- Connection to the exact definitions of Erdős problem 74. -/
namespace Erdos74.Obstruction
noncomputable section
open Classical Finset SimpleGraph Filter Erdos74
universe u
variable {V : Type u} {G : SimpleGraph V}

private theorem all_edges_witness (A : G.Subgraph) :
    A.edgeSet.ncard ∈ Erdos74.SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet,Set.Subset.rfl,?_,rfl⟩
  refine ⟨SimpleGraph.Coloring.mk (fun _ ↦ (0 : Fin 2)) ?_⟩
  intro v w h
  exact False.elim (h.2 h.1)

private theorem edges_sub (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet ⊆ (hA.toFinset.sym2 : Set (Sym2 V)) := by
  intro e
  induction e using Sym2.inductionOn with
  | _ v w =>
    intro h
    apply Finset.mk_mem_sym2_iff.mpr
    exact ⟨hA.mem_toFinset.mpr (A.edge_vert h),hA.mem_toFinset.mpr (A.edge_vert (A.adj_symm h))⟩

/-- The finite vertex count gives a uniform upper bound, so `le_csSup` applies. -/
private theorem dists_bounded (G : SimpleGraph V) (n : ℕ) :
    BddAbove (Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨(n+1).choose 2,?_⟩
  rintro m ⟨A,hn,hA,rfl⟩
  have hz : hA.toFinset.card = n := (Set.ncard_eq_toFinset_card _ hA).symm.trans hn
  calc Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard := Nat.sInf_le (all_edges_witness A)
    _ ≤ (hA.toFinset.sym2 : Set (Sym2 V)).ncard := Set.ncard_le_ncard (edges_sub A hA)
    _ = (n+1).choose 2 := by rw [Set.ncard_coe_finset,Finset.card_sym2,hz]

private theorem deletion_of_profile (hG : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ slow n)
    (A : G.Subgraph) (hA : A.verts.Finite) :
    ∃ D ⊆ A.edgeSet, (A.deleteEdges D).coe.IsBipartite ∧ D.ncard ≤ slow A.verts.ncard := by
  have hm : Erdos74.SimpleGraph.minEdgeDistToBipartite A ∈
      Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G A.verts.ncard := ⟨A,rfl,hA,rfl⟩
  have hle := (le_csSup (dists_bounded G A.verts.ncard) hm).trans (hG A.verts.ncard)
  obtain ⟨D,hD,hb,hn⟩ := Nat.sInf_mem ⟨_,all_edges_witness A⟩
  exact ⟨D,hD,hb,hn ▸ hle⟩

private def el (e : Sym2 V) : V := e.out.1
private def er (e : Sym2 V) : V := e.out.2
private theorem repr_edge (e : Sym2 V) : s(el e,er e) = e := Quot.out_eq e

/-- Apply the deletion bound to the induced graph on the endpoints of the tested edges. -/
private theorem local_of_profile (hG : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ slow n)
    (E : Finset (Sym2 V)) (hE : (E : Set (Sym2 V)) ⊆ G.edgeSet) : Local el er E := by
  intro k W hW hw
  let S := ends el er W
  let A := (⊤ : G.Subgraph).induce (S : Set V)
  have hA : A.verts.Finite := S.finite_toSet
  obtain ⟨D,hD,⟨q⟩,hcard⟩ := deletion_of_profile hG A hA
  let c (v : V) := if h : v ∈ S then finTwoEquiv (q ⟨v,h⟩) else false
  have hsub : (bad el er W c : Set (Sym2 V)) ⊆ D := by
    intro e he
    obtain ⟨he,hm⟩ := (mem_bad el er).mp he
    by_contra hn
    have hL : el e ∈ S := left_end el er he
    have hR : er e ∈ S := right_end el er he
    have ha : G.Adj (el e) (er e) := G.mem_edgeSet.mp <| (repr_edge e).symm ▸ hE (hW he)
    have hadj : (A.deleteEdges D).coe.Adj ⟨el e,hL⟩ ⟨er e,hR⟩ :=
      ⟨⟨hL,hR,ha⟩, by change s(el e,er e) ∉ D; rwa [repr_edge]⟩
    apply q.valid hadj
    apply finTwoEquiv.injective
    simpa [c,hL,hR] using hm
  have hDf := hA.toFinset.sym2.finite_toSet.subset (hD.trans (edges_sub A hA))
  have h1 := Set.ncard_le_ncard hsub hDf
  have h2 : S.card ≤ 2 * cap k := (card_ends el er W).trans (Nat.mul_le_mul_left 2 hw)
  have hs : A.verts.ncard = S.card := by simp [A]
  rw [hs] at hcard
  exact ⟨c,by simpa using h1.trans (hcard.trans (slow_le h2))⟩

/-- The explicit divergent budget forces four-colorability, in every universe. -/
theorem four_colorable (hG : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ slow n) : G.Colorable 4 := by
  have hfinite (s : Finset V) : ∃ d : V → Bool × Bool,
      ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → d x ≠ d y := by
    let E := s.sym2.filter (· ∈ G.edgeSet)
    obtain ⟨d,hd⟩ := four el er E (local_of_profile hG E (fun _ he ↦ (mem_filter.mp he).2))
    refine ⟨d,?_⟩
    intro x hx y hy hadj hxy
    have he : s(x,y) ∈ E := mem_filter.mpr ⟨mk_mem_sym2_iff.mpr ⟨hx,hy⟩, G.mem_edgeSet.mpr hadj⟩
    apply hd _ he
    rcases Sym2.eq_iff.mp (repr_edge s(x,y)) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp_all
  -- Compactness upgrades the colorings of all finite vertex sets to a coloring of G.
  choose d hd using hfinite
  obtain ⟨p,hp⟩ := Finset.rado_selection (β := fun _ : V ↦ Bool × Bool) d
  let q : G.Coloring (Bool × Bool) := SimpleGraph.Coloring.mk p (by
    intro x y ha
    obtain ⟨t,ht,h⟩ := hp {x,y}
    have hx : x ∈ ({x,y} : Finset V) := by simp
    have hy : y ∈ ({x,y} : Finset V) := by simp
    rw [h x hx,h y hy]
    exact hd t x (ht hx) y (ht hy) ha)
  simpa using q.colorable

end
end Erdos74.Obstruction

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨V, G, hinf, hprof⟩ := h Erdos74.Obstruction.slow Erdos74.Obstruction.slow_tendsto
  have hle := (Erdos74.Obstruction.four_colorable hprof).chromaticNumber_le
  simp [hinf] at hle
