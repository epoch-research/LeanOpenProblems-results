import FormalConjecturesUtil
import Submission.FiniteBound
import Submission.Finish
import Submission.Slow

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

private lemma allEdges_bipartite {G : SimpleGraph V} (A : G.Subgraph) :
    (A.deleteEdges A.edgeSet).coe.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun _ ↦ 0) ?_⟩
  intro u v h
  exact (h.2 h.1).elim

private lemma edgePairs_sub {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet ⊆ (fun p : V × V ↦ s(p.1,p.2)) '' (A.verts ×ˢ A.verts) := by
  rintro e; induction e using Sym2.ind with | h v w =>
    intro h
    exact ⟨(v,w), ⟨A.edge_vert h, A.edge_vert (A.adj_symm h)⟩, rfl⟩

lemma finiteEdgeSet_of_verts {G : SimpleGraph V} {A : G.Subgraph} (hA : A.verts.Finite) :
    A.edgeSet.Finite := ((hA.prod hA).image _).subset (edgePairs_sub A)

lemma edgePairs_count {G : SimpleGraph V} {A : G.Subgraph} (hA : A.verts.Finite) :
    A.edgeSet.ncard ≤ A.verts.ncard * A.verts.ncard := calc
  A.edgeSet.ncard ≤ ((fun p : V × V ↦ s(p.1,p.2)) '' (A.verts ×ˢ A.verts)).ncard :=
    Set.ncard_le_ncard (edgePairs_sub A) ((hA.prod hA).image _)
  _ ≤ (A.verts ×ˢ A.verts).ncard := Set.ncard_image_le (hA.prod hA)
  _ = _ := Set.ncard_prod

lemma bddSubgraphDists (G : SimpleGraph V) (n : ℕ) :
    BddAbove (G.subgraphEdgeDistsToBipartite n) := by
  use n * n
  rintro _ ⟨A,rfl,hA,rfl⟩
  exact (Nat.sInf_le (s := SimpleGraph.edgeDistancesToBipartite A)
    ⟨A.edgeSet,Set.Subset.rfl,allEdges_bipartite A,rfl⟩).trans (edgePairs_count hA)

lemma maxDist_le_iff {G : SimpleGraph V} {f : ℕ → ℕ} :
    (∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) ↔ ∀ (A : G.Subgraph),
    A.verts.Finite → ∃ E ⊆ A.edgeSet, E.ncard ≤ f A.verts.ncard ∧ (A.deleteEdges E).coe.IsBipartite := by
  constructor
  · intro h A hA
    have hmem : SimpleGraph.minEdgeDistToBipartite A ∈ G.subgraphEdgeDistsToBipartite A.verts.ncard :=
      ⟨A,rfl,hA,rfl⟩
    have hle := ((csSup_le_iff' (bddSubgraphDists G _)).1 (h A.verts.ncard) _ hmem)
    obtain ⟨E,hE,hB,hEq⟩ := Nat.sInf_mem (s := SimpleGraph.edgeDistancesToBipartite A)
      ⟨_,A.edgeSet,Set.Subset.rfl,allEdges_bipartite A,rfl⟩
    exact ⟨E,hE,hle.trans_eq' hEq.symm,hB⟩
  · intro h n
    apply csSup_le'
    rintro _ ⟨A,rfl,hA,rfl⟩
    obtain ⟨E,hE,hCard,hB⟩ := h A hA
    exact (Nat.sInf_le (s := SimpleGraph.edgeDistancesToBipartite A) ⟨E,hE,hB,rfl⟩).trans hCard

lemma maxDist_le_iff_repair {G : SimpleGraph V} {f : ℕ → ℕ} :
    (∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) ↔
    ∀ W : Finset V, E74.Repair G W (f W.card) := by
  rw [maxDist_le_iff]
  classical
  constructor
  · intro h W
    let A := (⊤ : G.Subgraph).induce (W : Set V)
    have hA : A.verts.Finite := W.finite_toSet
    obtain ⟨E,hE,hn,⟨c⟩⟩ := h A hA
    have hEf := (finiteEdgeSet_of_verts hA).subset hE
    refine ⟨hEf.toFinset, ?_, ?_⟩
    · simpa [A, ←Set.ncard_eq_toFinset_card] using hn
    · use fun x ↦ if hx : x ∈ W then finTwoEquiv (c ⟨x,hx⟩) else false
      intro x y hx hy hxy he
      simp only [hx, hy, dite_true, ne_eq, Equiv.apply_eq_iff_eq]
      apply c.valid
      exact ⟨⟨hx,hy,hxy⟩, fun h ↦ he (hEf.mem_toFinset.2 h)⟩
  · intro h A hA
    obtain ⟨E,hE,c,hc⟩ := h hA.toFinset
    refine ⟨A.edgeSet ∩ (E : Set (Sym2 V)), Set.inter_subset_left, ?_, ?_⟩
    · calc
        (A.edgeSet ∩ (E : Set (Sym2 V))).ncard ≤ (E : Set (Sym2 V)).ncard :=
          Set.ncard_le_ncard Set.inter_subset_right E.finite_toSet
        (E : Set (Sym2 V)).ncard ≤ f A.verts.ncard := by simpa [Set.ncard_eq_toFinset_card A.verts hA] using hE
    · refine ⟨SimpleGraph.Coloring.mk (fun x ↦ finTwoEquiv.symm (c x.val)) ?_⟩
      intro x y hxy hEq
      obtain ⟨hxy,he⟩ := (Subgraph.deleteEdges_adj _ _ _).1 hxy
      apply hc (hA.mem_toFinset.2 x.prop) (hA.mem_toFinset.2 y.prop) (A.adj_sub hxy)
        (fun h ↦ he ⟨hxy,h⟩)
      exact finTwoEquiv.symm.injective hEq

end Erdos74

private theorem erdos74_from_cap (cap : ℕ → ℕ → ℕ → ℕ)
    (hcap : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (S : Finset V)
      (r : ℕ) (D : Finset (Sym2 V)), ¬ E74.Patch G (E74.ball G S r) D →
      ∃ W : Finset V, W ⊆ E74.ball G S r ∧ W.card ≤ cap S.card r D.card ∧ ¬ E74.Patch G W D) :
    ¬ (type_of% @Erdos74.erdos_74.{u}) := by
  intro h
  obtain ⟨f, hf, hslow⟩ := E74.exists_slow_seq (E74.testSize cap)
  obtain ⟨V, G, hchrom, hG⟩ := h f hf
  have hr := (Erdos74.maxDist_le_iff_repair (G := G) (f := f)).mp hG
  have hfin := fun {V' : Type u} [Fintype V'] (G' : SimpleGraph V') =>
    E74.colorable_finite_of_small cap f G' (hcap G') hslow
  have hc : G.Colorable 4 := E74.finite_repair_transfer f 4 (@hfin) G hr
  exact (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨4, hc⟩) hchrom

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := sorry
