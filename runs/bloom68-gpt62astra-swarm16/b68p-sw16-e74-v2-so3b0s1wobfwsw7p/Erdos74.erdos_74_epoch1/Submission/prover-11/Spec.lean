import FormalConjecturesUtil
import Submission.CenterBall
import Submission.ShortDeletion
import Submission.Region
import Submission.Layer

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

namespace Erdos74
variable {W : Type*} {G : SimpleGraph W}

private theorem allEdges_admissible (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ?_, rfl⟩
  refine ⟨SimpleGraph.Coloring.mk (fun _ ↦ (0 : Fin 2)) ?_⟩
  intro a b hab
  exact (hab.2 hab.1).elim

private theorem subEdges_subset (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet ⊆ (hA.toFinset.sym2 : Set (Sym2 W)) := by
  intro e he
  apply Finset.mem_sym2_iff.mpr
  intro v hv
  exact hA.mem_toFinset.mpr (A.mem_verts_of_mem_edge he hv)

private theorem subgraphDists_bdd (n : ℕ) :
    BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  classical
  refine ⟨(n + 1).choose 2, ?_⟩
  rintro _ ⟨A, hcard, hfin, rfl⟩
  refine (csInf_le' (allEdges_admissible A)).trans ?_
  calc
    A.edgeSet.ncard ≤ (hfin.toFinset.sym2 : Set (Sym2 W)).ncard :=
      Set.ncard_le_ncard (subEdges_subset A hfin) (Finset.finite_toSet _)
    _ = (n + 1).choose 2 := by
      simp only [Set.ncard_coe_finset, Finset.card_sym2, ← hcard]
      congr 2
      exact (Set.ncard_coe_finset hfin.toFinset ▸ by rw [Set.Finite.coe_toFinset])

/-- Extract an attaining finite deletion set for the induced graph on `X`. -/
theorem localDeletion (G : SimpleGraph W) (f : ℕ → ℕ)
    (h : ∀ n, SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) (X : Finset W) :
    ∃ E : Finset (Sym2 W), E.card ≤ f X.card ∧
      ((G.deleteEdges (E : Set (Sym2 W))).induce (X : Set W)).IsBipartite := by
  classical
  let A := (⊤ : G.Subgraph).induce (X : Set W)
  have hfin : A.verts.Finite := X.finite_toSet
  have hm : SimpleGraph.minEdgeDistToBipartite A ≤ f X.card := by
    refine (le_csSup (subgraphDists_bdd X.card) ?_).trans (h _)
    exact ⟨A, Set.ncard_coe_finset _, hfin, rfl⟩
  have hl : SimpleGraph.minEdgeDistToBipartite A ∈ SimpleGraph.edgeDistancesToBipartite A :=
    csInf_mem ⟨_, allEdges_admissible A⟩
  rcases hl with ⟨E, hsub, hb, hcard⟩
  have hef : E.Finite := (Finset.finite_toSet hfin.toFinset.sym2).subset <|
    hsub.trans (subEdges_subset A hfin)
  refine ⟨hef.toFinset, ?_, ?_⟩
  · have hc := Set.ncard_coe_finset hef.toFinset
    rw [Set.Finite.coe_toFinset] at hc
    exact hc ▸ hcard ▸ hm
  · rw [Set.Finite.coe_toFinset]
    refine hb.mono_left ?_
    intro x y hxy
    exact ⟨⟨x.2, y.2, (SimpleGraph.deleteEdges_adj.mp hxy).1⟩,
      (SimpleGraph.deleteEdges_adj.mp hxy).2⟩

private theorem exists_slowly_diverging (N : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ i n, n ≤ N i → f n ≤ i := by
  classical
  have hex (n : ℕ) : ∃ i, n ≤ i + N i := ⟨n, Nat.le_add_right _ _⟩
  let f (n : ℕ) := Nat.find (hex n)
  refine ⟨f, tendsto_atTop_atTop.mpr ?_, ?_⟩
  · intro b
    refine ⟨(Finset.range b).sup (fun i => i + N i) + 1, ?_⟩
    intro n hn
    by_contra! h
    have hmem : f n ∈ Finset.range b := Finset.mem_range.mpr h
    have hs := Finset.le_sup (f := fun i => i + N i) hmem
    have hle : n ≤ f n + N (f n) := Nat.find_spec (hex n)
    omega
  · intro i n hn
    exact Nat.find_min' (hex n) (le_trans hn (Nat.le_add_left _ _))

end Erdos74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  classical
  intro h
  let L (i : ℕ) := (2*(i+1)+1)*(4*(i+2)^2+1)
  obtain ⟨f,hf,hsmall⟩ := Erdos74.exists_slowly_diverging fun i => (L i + 1) ^ (i+1)
  obtain ⟨V,G,hχ,hb⟩ := h f hf
  have dels (i : ℕ) := Erdos74.short_deletion_of_local G (L i) i (by
    intro X hx
    obtain ⟨E,he,hbip⟩ := Erdos74.localDeletion G f hb X
    exact ⟨E,he.trans (hsmall i X.card hx),hbip⟩)
  choose E hcard hwalk using dels
  obtain ⟨S,hS₀,hnested,hends,hsize⟩ := Erdos74.exists_edgeCenters E hcard
  let U (i : ℕ) := Erdos74.vertexRegion G (S i) i
  have hc : G.Colorable 4 := by
    apply Erdos74.layerColorable G U (by simp [U,hS₀])
    · exact fun i _ _ hxi hxy => Erdos74.vertexRegion_adj G (hnested i) hxi hxy
    · intro i
      apply Erdos74.vertexRegion_layer_bipartite G (S i) (S (i+1)) i (E i) (hends i) (hnested i)
      apply Erdos74.color_union_balls_linear
      intro x p hp
      apply hwalk i _ _ (hp.trans ?_)
      exact Nat.mul_le_mul_left _ <| by
        have ht := hsize (i+1)
        change 2 * (S (i+1)).card + 1 ≤ 4*(i+2)^2+1
        omega
    · apply Erdos74.outsideColorable G U E L _ _ hwalk
      · exact fun i _ _ he => Erdos74.vertexRegion_mem G (hends i he) i
      · intro m
        refine ⟨m, ?_⟩
        dsimp [L]
        nlinarith only [Nat.zero_le (4 * (m+2)^2), Nat.zero_le ((2*m+2)*(4*(m+2)^2))]
  exact (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨4,hc⟩) hχ
