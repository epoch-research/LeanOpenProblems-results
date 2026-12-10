import FormalConjecturesUtil
import Submission.Transversal
import Submission.Layers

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

namespace E74Proof

open Erdos74.SimpleGraph SimpleGraph

private theorem all_edges_feasible {V : Type*} {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, fun _ he ↦ he, ?_, rfl⟩
  exact ⟨Coloring.mk (fun _ ↦ 0) fun h ↦ (h.2 h.1).elim⟩

private theorem subgraph_distances_bddAbove {V : Type*} (G : SimpleGraph V) (n : ℕ) :
    BddAbove (subgraphEdgeDistsToBipartite G n) := by
  classical
  refine ⟨n.choose 2, ?_⟩
  rintro _ ⟨A, hcard, hfin, rfl⟩
  let := hfin.fintype
  calc
    minEdgeDistToBipartite A ≤ A.edgeSet.ncard := Nat.sInf_le (all_edges_feasible A)
    _ ≤ A.coe.edgeSet.ncard := by
      rw [← A.image_coe_edgeSet_coe]
      exact Set.ncard_image_le A.coe.edgeSet.toFinite
    _ = A.coe.edgeFinset.card := A.coe.edgeSet.ncard_eq_toFinset_card'
    _ ≤ (Fintype.card A.verts).choose 2 := SimpleGraph.card_edgeFinset_le_card_choose_two
    _ = n.choose 2 := by simp [← Nat.card_eq_fintype_card, hcard]

/-- On each finite vertex set, deleting at most the prescribed number of edges
leaves a proper two-coloring, which we extend by zero outside the set. -/
theorem local_coloring {V : Type*} (G : SimpleGraph V) (f : ℕ → ℕ)
    (h : ∀ n, maxSubgraphEdgeDistToBipartite G n ≤ f n) (S : Finset V) :
    ∃ D : Finset (Sym2 V), D.card ≤ f S.card ∧ ∃ c : V → Fin 2,
      ∀ {x y : V}, x ∈ S → y ∈ S → G.Adj x y → s(x,y) ∉ D → c x ≠ c y := by
  classical
  let A := (⊤ : G.Subgraph).induce (S : Set V)
  have hA : A.verts.Finite := S.finite_toSet
  have hAn : A.verts.ncard = S.card := Set.ncard_coe_finset S
  have hmax : minEdgeDistToBipartite A ≤ maxSubgraphEdgeDistToBipartite G S.card :=
    le_csSup (subgraph_distances_bddAbove G S.card) ⟨A, hAn, hA, rfl⟩
  have hatt : minEdgeDistToBipartite A ∈ edgeDistancesToBipartite A :=
    Nat.sInf_mem ⟨_, all_edges_feasible A⟩
  obtain ⟨E, hE, ⟨b⟩, hsize⟩ := hatt
  have hAE : A.edgeSet.Finite := by
    let := hA.fintype
    rw [← A.image_coe_edgeSet_coe]
    exact A.coe.edgeSet.toFinite.image _
  have hEf : E.Finite := hAE.subset hE
  refine ⟨hEf.toFinset, ?_, fun v ↦ if hv : v ∈ S then b ⟨v, hv⟩ else 0, ?_⟩
  · rw [← E.ncard_eq_toFinset_card hEf, hsize]
    exact hmax.trans (h S.card)
  · intro x y hx hy hxy hkeep
    simp only [dif_pos hx, dif_pos hy]
    apply b.valid
    exact ⟨⟨hx, hy, hxy⟩, fun he ↦ hkeep (hEf.mem_toFinset.mpr he)⟩

/-- Choose a divergent function which is still at most `k` anywhere a
scale-`k` obstruction witness could fit. -/
private theorem exists_slow (B : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ n k, n ≤ B k → f n ≤ k := by
  let T (k : ℕ) := B k + k
  have cover (n : ℕ) : ∃ k, n ≤ T k := ⟨n, Nat.le_add_left _ _⟩
  let f (n : ℕ) := Nat.find (cover n)
  refine ⟨f, tendsto_atTop_atTop.mpr ?_, ?_⟩
  · intro b
    refine ⟨(Finset.range b).sup T + 1, ?_⟩
    intro n hn
    by_contra! hb
    have hnT : n ≤ T (f n) := Nat.find_spec (cover n)
    have hT : T (f n) ≤ (Finset.range b).sup T := Finset.le_sup (Finset.mem_range.mpr hb)
    omega
  · intro n k h
    exact Nat.find_min' (cover n) (h.trans (Nat.le_add_right _ _))

end E74Proof

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨f, hf, hbudget⟩ := E74Proof.exists_slow
    (fun i => E74Proof.witnessSize (E74Proof.lengthScale i) i)
  obtain ⟨V, G, hχ, hlocal⟩ := h f hf
  have transversals (i : ℕ) : ∃ D : Finset (Sym2 V), D.card ≤ i ∧
      ∀ v (p : (G.deleteEdges (D : Set (Sym2 V))).Walk v v),
        p.length ≤ E74Proof.lengthScale i → Even p.length := by
    apply E74Proof.short_transversal
    intro S hsize
    obtain ⟨D, hcard, hc⟩ := E74Proof.local_coloring G f hlocal S
    exact ⟨D, hcard.trans (hbudget S.card i hsize), hc⟩
  choose D hcard hloops using transversals
  exact E74Proof.finiteColorOfTransversals G D hcard hloops hχ
