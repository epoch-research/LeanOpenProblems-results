import FormalConjecturesUtil
import Submission.Cover
import Submission.Hit
import Submission.Shell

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

/-- A finite vertex set supports at most its squared cardinality in edges. -/
private theorem edgeSet_bound74 {V : Type*} {G : SimpleGraph V} (A : G.Subgraph)
    (hf : A.verts.Finite) : A.edgeSet.Finite ∧ A.edgeSet.ncard ≤ A.verts.ncard * A.verts.ncard := by
  let f : V × V → Sym2 V := fun p ↦ s(p.1, p.2)
  have hs : A.edgeSet ⊆ f '' (A.verts ×ˢ A.verts) := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      have hab : A.Adj a b := he
      exact ⟨(a,b), ⟨hab.fst_mem, hab.snd_mem⟩, rfl⟩
  have hi := (hf.prod hf).image f
  exact ⟨hi.subset hs, (Set.ncard_le_ncard hs hi).trans ((Set.ncard_image_le (hf.prod hf)).trans
    Set.ncard_prod.le)⟩

private theorem allEdges_mem_distances {V : Type*} {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ?_, rfl⟩
  refine ⟨⟨fun _ ↦ 0, ?_⟩⟩
  intro a b hab
  exact (hab.2 hab.1).elim

private theorem distances_bdd74 {V : Type*} (G : SimpleGraph V) (n : ℕ) :
    BddAbove (G.subgraphEdgeDistsToBipartite n) := by
  refine ⟨n * n, ?_⟩
  rintro _ ⟨A, hcard, hf, rfl⟩
  exact (Nat.sInf_le (allEdges_mem_distances A)).trans (hcard ▸ (edgeSet_bound74 A hf).2)

private theorem local_deletion74 {V : Type*} (G : SimpleGraph V) (s : Finset V) :
    ∃ D : Finset (Sym2 V), D.card ≤ G.maxSubgraphEdgeDistToBipartite s.card ∧
      ((G.deleteEdges (D : Set (Sym2 V))).induce (s : Set V)).IsBipartite := by
  classical
  let A := (⊤ : G.Subgraph).induce (s : Set V)
  have hf : A.verts.Finite := s.finite_toSet
  have hm : SimpleGraph.minEdgeDistToBipartite A ≤ G.maxSubgraphEdgeDistToBipartite s.card :=
    le_csSup (distances_bdd74 G _) ⟨A, Set.ncard_coe_finset s, hf, rfl⟩
  have hmin := Nat.sInf_mem (s := SimpleGraph.edgeDistancesToBipartite A)
    ⟨A.edgeSet.ncard, allEdges_mem_distances A⟩
  obtain ⟨D, hD, ⟨c⟩, hDc⟩ := hmin
  have hfin : D.Finite := (edgeSet_bound74 A hf).1.subset hD
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · simpa only [← Set.ncard_eq_toFinset_card D hfin, hDc, SimpleGraph.minEdgeDistToBipartite] using hm
  · refine ⟨⟨c, ?_⟩⟩
    intro x y hxy
    apply c.map_rel'
    refine ⟨⟨x.2, y.2, hxy.1⟩, ?_⟩
    simpa using (SimpleGraph.deleteEdges_adj.mp hxy).2

/-- Restrict the deletion certificate to finite induced graphs, preserving its size. -/
private theorem local_deletion_induce74 {V : Type*} (G : SimpleGraph V) (t : Finset V)
    (s : Finset (t : Set V)) :
    ∃ D : Finset (Sym2 (t : Set V)), D.card ≤ G.maxSubgraphEdgeDistToBipartite s.card ∧
      ((((G.induce (t : Set V)).deleteEdges (D : Set _))).induce (s : Set _)).IsBipartite := by
  classical
  let e : (t : Set V) ↪ V := .subtype _
  obtain ⟨D, hD, ⟨c⟩⟩ := local_deletion74 G (s.map e)
  let D' := D.preimage e.sym2Map e.sym2Map.injective.injOn
  refine ⟨D', ?_, ?_⟩
  · have hle : D'.card ≤ D.card := by
      dsimp only [D']
      rw [Finset.card_preimage]
      exact Finset.card_filter_le _ _
    simpa only [Finset.card_map] using hle.trans hD
  · let j (x : (s : Set (t : Set V))) : (s.map e : Finset V) :=
      ⟨e x.1, Finset.mem_map_of_mem e x.property⟩
    refine ⟨⟨fun x ↦ c (j x), ?_⟩⟩
    intro x y hxy
    apply c.map_rel'
    apply SimpleGraph.deleteEdges_adj.mpr
    have hh := SimpleGraph.deleteEdges_adj.mp hxy
    refine ⟨hh.1, ?_⟩
    intro he
    exact hh.2 (Finset.mem_preimage.2 he)

private theorem fourColor_compact74 {V : Type*} (G : SimpleGraph V)
    (h : ∀ t : Finset V, (G.induce (t : Set V)).Colorable 4) : G.Colorable 4 := by
  classical
  let c (t : Finset V) := (h t).some
  obtain ⟨χ, hχ⟩ := Finset.rado_selection_subtype (β := fun _ : V ↦ Fin 4)
    (fun s x ↦ c s x)
  refine ⟨⟨χ, ?_⟩⟩
  intro x y hxy
  obtain ⟨t, hsub, hmatch⟩ := hχ {x,y}
  let a : ↥({x,y} : Finset V) := ⟨x, by simp⟩
  let b : ↥({x,y} : Finset V) := ⟨y, by simp⟩
  change χ a.1 ≠ χ b.1
  rw [hmatch a, hmatch b]
  exact (c t).map_rel' hxy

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
  classical
  intro conj
  let R (i : ℕ) := (i+10)^5
  obtain ⟨f, hf, hslow⟩ := Erdos74.exists_slow (fun i ↦ Erdos74.witnessBound (2*R i+1) i)
  obtain ⟨V, G, htop, hlocal⟩ := conj f hf
  have col : G.Colorable 4 := by
    apply Erdos74.fourColor_compact74
    intro t
    apply Erdos74.shell_colorable
    intro i
    obtain ⟨H,T,hcap,hedge,hshort⟩ := Erdos74.short_cut (G.induce (t : Set V)) (2*R i+1) i (by
      intro s hs
      obtain ⟨D, hD, hb⟩ := Erdos74.local_deletion_induce74 G t s
      exact ⟨D, hD.trans ((hlocal s.card).trans (hslow i s.card hs)), hb⟩)
    exact ⟨H,T,hcap,@hedge,Erdos74.ball_bip_of_short H (R i) hshort⟩
  have hfin := col.chromaticNumber_le
  rw [htop] at hfin
  exact (not_le_of_gt (ENat.natCast_lt_top 4)) hfin
