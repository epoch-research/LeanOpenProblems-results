import FormalConjecturesUtil
import Submission.ShortOddWalks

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

namespace Erdos74.Counterexample

universe u
variable {V : Type u} {G : SimpleGraph V}

private lemma edge_bounds (A : G.Subgraph) (h : A.verts.Finite) :
    A.edgeSet.Finite ∧ A.edgeSet.ncard ≤ A.verts.ncard * A.verts.ncard := by
  let p : V × V → Sym2 V := fun z ↦ s(z.1, z.2)
  have hsub : A.edgeSet ⊆ p '' (A.verts ×ˢ A.verts) := by
    rintro e he
    induction e using Sym2.ind with
    | h v w => exact ⟨(v, w), ⟨A.edge_vert he, A.edge_vert he.symm⟩, rfl⟩
  have hf := (h.prod h).image p
  refine ⟨hf.subset hsub, (Set.ncard_le_ncard hsub hf).trans ?_⟩
  simpa only [Set.ncard_prod] using (Set.ncard_image_le (f := p) (h.prod h))

private lemma delall (A : G.Subgraph) : A.edgeSet.ncard ∈
    Erdos74.SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, fun {_} h ↦ h, ?_, rfl⟩
  refine ⟨⟨fun _ ↦ 0, ?_⟩⟩
  intro v w h
  have : A.Adj v w ∧ s((v : V), w) ∉ A.edgeSet := h
  exact False.elim (this.2 this.1)

private lemma subbdd (G : SimpleGraph V) (n : ℕ) :
    BddAbove (Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  use n * n
  rintro _ ⟨A, rfl, hfin, rfl⟩
  exact (Nat.sInf_le (delall A)).trans (edge_bounds A hfin).2

/-- Apply the supremum bound to the induced subgraph on `S`. Its minimum is
attained, since deleting every edge is one way to make it bipartite. -/
lemma localCut_of_spec (f : ℕ → ℕ)
    (hg : ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) : LocalCut G f := by
  classical
  intro S
  let A := (⊤ : G.Subgraph).induce (S : Set V)
  have hA : A.verts.Finite := S.finite_toSet
  have hAc : A.verts.ncard = S.card := Set.ncard_coe_finset S
  have hmin : Erdos74.SimpleGraph.minEdgeDistToBipartite A ∈
      Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G S.card := ⟨A, hAc, hA, rfl⟩
  have hbound := (le_csSup (subbdd G S.card) hmin).trans (hg S.card)
  have hmem := Nat.sInf_mem (Set.nonempty_of_mem (delall A))
  obtain ⟨F, hFsub, hb, heq⟩ := hmem
  have hFfin := (edge_bounds A hA).1.subset hFsub
  refine ⟨hFfin.toFinset, ?_, ?_⟩
  · have : F.ncard ≤ f S.card := heq ▸ hbound
    simpa [← Set.ncard_coe_finset] using this
  · obtain ⟨c⟩ := hb
    refine ⟨fun v ↦ if hv : v ∈ S then c ⟨v, hv⟩ else 0, ?_⟩
    intro v w hv hw ha
    have hv' : v ∈ S := hv
    have hw' : w ∈ S := hw
    simp only [dif_pos hv', dif_pos hw']
    apply c.valid
    change (v ∈ (S : Set V) ∧ w ∈ (S : Set V) ∧ G.Adj v w) ∧ s(v, w) ∉ F
    refine ⟨⟨hv, hw, ha.1⟩, ?_⟩
    simpa only [Set.Finite.coe_toFinset] using (SimpleGraph.deleteEdges_adj.mp ha).2

theorem four_of_spec (G : SimpleGraph V)
    (h : ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ witness n) :
    G.chromaticNumber ≤ 4 := (finite_colors (localCut_of_spec witness h)).chromaticNumber_le

end Erdos74.Counterexample

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨V, G, hχ, hf⟩ := h Erdos74.Counterexample.witness Erdos74.Counterexample.witness_div
  have h4 := Erdos74.Counterexample.four_of_spec G hf
  rw [hχ] at h4
  exact (not_le_of_gt (ENat.natCast_lt_top 4)) h4
