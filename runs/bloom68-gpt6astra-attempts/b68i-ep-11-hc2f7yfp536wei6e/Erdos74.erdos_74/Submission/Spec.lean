import FormalConjecturesUtil
import Submission.GraphTools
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

/-- A finite subgraph has finitely many edges, with a uniform square bound. -/
theorem subgraph_edgeSet_finite_and_ncard_le {G : SimpleGraph V} (A : G.Subgraph)
    (hA : A.verts.Finite) : A.edgeSet.Finite ∧ A.edgeSet.ncard ≤ A.verts.ncard ^ 2 := by
  let q : V × V → Sym2 V := fun p => s(p.1, p.2)
  have hsub : A.edgeSet ⊆ q '' (A.verts ×ˢ A.verts) := by
    intro e he
    induction e using Sym2.ind with
    | h v w =>
      have hadj : A.Adj v w := he
      exact ⟨(v, w), ⟨hadj.fst_mem, hadj.snd_mem⟩, rfl⟩
  have hfin := (hA.prod hA).image q
  refine ⟨hfin.subset hsub, ?_⟩
  calc
    A.edgeSet.ncard ≤ (q '' (A.verts ×ˢ A.verts)).ncard :=
      Set.ncard_le_ncard hsub hfin
    _ ≤ (A.verts ×ˢ A.verts).ncard := Set.ncard_image_le (hA.prod hA)
    _ = A.verts.ncard ^ 2 := by rw [Set.ncard_prod, pow_two]

/-- Deleting every edge is always a feasible bipartizing deletion. -/
theorem edgeSet_ncard_mem_edgeDistancesToBipartite {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ?_, rfl⟩
  refine ⟨Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
  intro v w hvw
  exact False.elim (hvw.2 hvw.1)

/-- The minimum deletion distance is attained. -/
theorem minEdgeDistToBipartite_mem {G : SimpleGraph V} (A : G.Subgraph) :
    SimpleGraph.minEdgeDistToBipartite A ∈ SimpleGraph.edgeDistancesToBipartite A :=
  Nat.sInf_mem ⟨_, edgeSet_ncard_mem_edgeDistancesToBipartite A⟩

/-- The minima for subgraphs with a fixed finite number of vertices are uniformly bounded. -/
theorem minEdgeDistToBipartite_le_sq {G : SimpleGraph V} (A : G.Subgraph)
    (hA : A.verts.Finite) : SimpleGraph.minEdgeDistToBipartite A ≤ A.verts.ncard ^ 2 :=
  (Nat.sInf_le (edgeSet_ncard_mem_edgeDistancesToBipartite A)).trans
    (subgraph_edgeSet_finite_and_ncard_le A hA).2

/-- Boundedness is needed to use the natural-number supremum defining the maximum. -/
theorem subgraphEdgeDistsToBipartite_bddAbove (G : SimpleGraph V) (n : ℕ) :
    BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n ^ 2, ?_⟩
  rintro k ⟨A, hcard, hA, rfl⟩
  simpa only [hcard] using minEdgeDistToBipartite_le_sq A hA

/-- Every finite subgraph's minimum is bounded by the corresponding maximum. -/
theorem minEdgeDistToBipartite_le_max (G : SimpleGraph V) (A : G.Subgraph)
    (hA : A.verts.Finite) :
    SimpleGraph.minEdgeDistToBipartite A ≤ G.maxSubgraphEdgeDistToBipartite A.verts.ncard := by
  exact le_csSup (subgraphEdgeDistsToBipartite_bddAbove G _) ⟨A, rfl, hA, rfl⟩

/-- Convert the maximum-distance bound into finite deletions on `onSet`, extending
    the coloring by zero on the isolated vertices outside the finite set. -/
theorem localBound_of_max (G : SimpleGraph V) (f : ℕ → ℕ)
    (h : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) :
    Erdos74Proof.LocalBound G f := by
  classical
  intro S
  let A : G.Subgraph := (⊤ : G.Subgraph).induce (S : Set V)
  have hA : A.verts.Finite := S.finite_toSet
  have hcard : A.verts.ncard = S.card := by simp [A]
  obtain ⟨E, hE, hB, hmin⟩ := minEdgeDistToBipartite_mem A
  have hfin : E.Finite := (subgraph_edgeSet_finite_and_ncard_le A hA).1.subset hE
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · calc
      hfin.toFinset.card = E.ncard := (Set.ncard_eq_toFinset_card E hfin).symm
      _ = SimpleGraph.minEdgeDistToBipartite A := hmin
      _ ≤ G.maxSubgraphEdgeDistToBipartite A.verts.ncard :=
        minEdgeDistToBipartite_le_max G A hA
      _ ≤ f A.verts.ncard := h _
      _ = f S.card := congrArg f hcard
  · obtain ⟨c⟩ := hB
    refine ⟨Coloring.mk (fun v => if hv : v ∈ A.verts then c ⟨v, hv⟩ else 0) ?_⟩
    intro v w hvw
    obtain ⟨hvw, hnE⟩ := SimpleGraph.deleteEdges_adj.mp hvw
    have hv : v ∈ A.verts := hvw.2.1
    have hw : w ∈ A.verts := hvw.2.2
    have hAdj : (A.deleteEdges E).coe.Adj ⟨v, hv⟩ ⟨w, hw⟩ := by
      apply (Subgraph.deleteEdges_adj E v w).mpr
      refine ⟨⟨hv, hw, hvw.1⟩, ?_⟩
      simpa only [Set.Finite.coe_toFinset] using hnE
    simpa only [dif_pos hv, dif_pos hw] using c.valid hAdj

/-- Local deletion bounds pull back along injective graph homomorphisms. -/
theorem localBound_of_injective_hom {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {f : ℕ → ℕ} (φ : H →g G) (hφ : Function.Injective φ)
    (hG : Erdos74Proof.LocalBound G f) : Erdos74Proof.LocalBound H f := by
  classical
  intro S
  obtain ⟨D, hD, ⟨c⟩⟩ := hG (S.image φ)
  let E := D.preimage (Sym2.map φ) (Sym2.map.injective hφ).injOn
  refine ⟨E, ?_, ?_⟩
  · calc
      E.card ≤ D.card := by
        dsimp [E]
        rw [Finset.card_preimage]
        exact Finset.card_filter_le _ _
      _ ≤ f (S.image φ).card := hD
      _ = f S.card := by rw [Finset.card_image_of_injective _ hφ]
  · refine ⟨Coloring.mk (fun v => c (φ v)) ?_⟩
    intro v w hvw
    apply c.valid
    obtain ⟨hvw, hne⟩ := SimpleGraph.deleteEdges_adj.mp hvw
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨⟨φ.map_adj hvw.1, ?_, ?_⟩, ?_⟩
    · exact Finset.mem_image_of_mem φ hvw.2.1
    · exact Finset.mem_image_of_mem φ hvw.2.2
    · simpa only [E, Finset.mem_coe, Finset.mem_preimage, Sym2.map_mk] using hne

/-- The bridge is hereditary for arbitrary subgraphs, without a finite ambient vertex type. -/
theorem localBound_subgraph_of_max (G : SimpleGraph V) (f : ℕ → ℕ)
    (h : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) (A : G.Subgraph) :
    Erdos74Proof.LocalBound A.coe f :=
  localBound_of_injective_hom A.hom Subgraph.hom_injective (localBound_of_max G f h)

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
  intro h
  obtain ⟨V, G, hchrom, hlocal⟩ :=
    h Erdos74Proof.slowProfile Erdos74Proof.slowProfile_tendsto
  have hcolor : G.Colorable 5 := by
    apply SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom
    intro A hA
    letI : Fintype A.verts := hA.fintype
    exact Classical.choice (Erdos74Proof.colorable_of_localBound A.coe
      (Erdos74.localBound_subgraph_of_max G Erdos74Proof.slowProfile hlocal A))
  have hle := hcolor.chromaticNumber_le
  rw [hchrom] at hle
  exact (by norm_num : ¬ (⊤ : ℕ∞) ≤ 5) hle
