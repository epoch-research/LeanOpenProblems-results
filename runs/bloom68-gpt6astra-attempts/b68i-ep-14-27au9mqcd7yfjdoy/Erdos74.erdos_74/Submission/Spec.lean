import FormalConjecturesUtil
import Submission.SlowProfile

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

namespace Erdos74Aux

open SimpleGraph Erdos74

universe u v

variable {V : Type u} {G : SimpleGraph V}

/-- Every subgraph edge is represented by an ordered pair of its vertices. -/
theorem subgraph_edgeSet_subset_pairs (A : G.Subgraph) :
    A.edgeSet ⊆ (fun p : V × V => s(p.1, p.2)) '' (A.verts ×ˢ A.verts) := by
  intro e he
  induction e using Sym2.ind with
  | h a b =>
    have hab : A.Adj a b := he
    exact ⟨(a, b), ⟨hab.fst_mem, hab.snd_mem⟩, rfl⟩

/-- Finitely many vertices give a finite ambient edge set, even when `V` is infinite. -/
theorem subgraph_edgeSet_finite (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet.Finite :=
  ((hA.prod hA).image _).subset (subgraph_edgeSet_subset_pairs A)

/-- A deliberately loose uniform bound suffices for the conditional supremum. -/
theorem subgraph_edgeSet_ncard_le_square (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet.ncard ≤ A.verts.ncard ^ 2 := by
  calc
    A.edgeSet.ncard ≤
        ((fun p : V × V => s(p.1, p.2)) '' (A.verts ×ˢ A.verts)).ncard :=
      Set.ncard_le_ncard (subgraph_edgeSet_subset_pairs A) ((hA.prod hA).image _)
    _ ≤ (A.verts ×ˢ A.verts).ncard := Set.ncard_image_le (hA.prod hA)
    _ = A.verts.ncard ^ 2 := by rw [Set.ncard_prod, pow_two]

/-- Deleting the entire edge set always gives a valid distance. -/
theorem edgeSet_ncard_mem_edgeDistancesToBipartite (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ?_, rfl⟩
  refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
  intro x y hxy
  exact False.elim (hxy.2 hxy.1)

/-- The defining set of distances is nonempty without any finiteness assumption. -/
theorem edgeDistancesToBipartite_nonempty (A : G.Subgraph) :
    (SimpleGraph.edgeDistancesToBipartite A).Nonempty :=
  ⟨_, edgeSet_ncard_mem_edgeDistancesToBipartite A⟩

/-- The minimum distance is bounded by deleting all edges. -/
theorem minEdgeDistToBipartite_le_edgeSet_ncard (A : G.Subgraph) :
    SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard :=
  Nat.sInf_le (edgeSet_ncard_mem_edgeDistancesToBipartite A)

/-- A finite subgraph on `n` vertices has minimum distance at most `n²`. -/
theorem minEdgeDistToBipartite_le_square (A : G.Subgraph) (hA : A.verts.Finite) :
    SimpleGraph.minEdgeDistToBipartite A ≤ A.verts.ncard ^ 2 :=
  (minEdgeDistToBipartite_le_edgeSet_ncard A).trans
    (subgraph_edgeSet_ncard_le_square A hA)

/-- Boundedness needed before using `le_csSup` for the original natural-valued profile. -/
theorem subgraphEdgeDistsToBipartite_bddAbove (G : SimpleGraph V) (n : ℕ) :
    BddAbove (G.subgraphEdgeDistsToBipartite n) := by
  refine ⟨n ^ 2, ?_⟩
  rintro k ⟨A, hcard, hA, rfl⟩
  simpa only [hcard] using minEdgeDistToBipartite_le_square A hA

/-- Every finite subgraph distance is bounded by the original maximum profile. -/
theorem minEdgeDistToBipartite_le_max (A : G.Subgraph) (hA : A.verts.Finite) :
    SimpleGraph.minEdgeDistToBipartite A ≤ G.maxSubgraphEdgeDistToBipartite A.verts.ncard :=
  le_csSup (subgraphEdgeDistsToBipartite_bddAbove G A.verts.ncard)
    ⟨A, rfl, hA, rfl⟩

/-- The minimum is attained by a finite set of actual ambient subgraph edges. -/
theorem exists_optimal_bipartite_deletion (A : G.Subgraph) (hA : A.verts.Finite) :
    ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ E.Finite ∧
      E.ncard = SimpleGraph.minEdgeDistToBipartite A ∧ (A.deleteEdges E).coe.IsBipartite := by
  obtain ⟨E, hE, hB, hcard⟩ := Nat.sInf_mem (edgeDistancesToBipartite_nonempty A)
  exact ⟨E, hE, (subgraph_edgeSet_finite A hA).subset hE, hcard, hB⟩

/-- Pull an ambient finite edge deletion back to the vertex subtype.
The cardinality is unchanged because every deleted pair is a subgraph edge. -/
theorem exists_subgraph_deletion_finset (A : G.Subgraph) {E : Set (Sym2 V)}
    (hE : E ⊆ A.edgeSet) (hfinite : E.Finite) :
    ∃ D : Finset (Sym2 A.verts), D.card = E.ncard ∧
      A.coe.deleteEdges (D : Set (Sym2 A.verts)) = (A.deleteEdges E).coe := by
  classical
  let m : Sym2 A.verts → Sym2 V := Sym2.map Subtype.val
  have hm : Function.Injective m := Sym2.map.injective Subtype.val_injective
  have hpre : (m ⁻¹' E).Finite := Set.Finite.preimage hm.injOn hfinite
  have hrange : E ⊆ Set.range m := by
    intro e he
    have he' : e ∈ Sym2.map Subtype.val '' A.coe.edgeSet := by
      rw [A.image_coe_edgeSet_coe]
      exact hE he
    obtain ⟨e', _, he'⟩ := he'
    exact ⟨e', he'⟩
  refine ⟨hpre.toFinset, ?_, ?_⟩
  · exact (Set.ncard_eq_toFinset_card _ hpre).symm.trans
      (Set.ncard_preimage_of_injective_subset_range hm hrange)
  · rw [hpre.coe_toFinset]
    exact (SimpleGraph.Subgraph.coe_deleteEdges_eq E).symm

/-- An optimal deletion is also a finset of pairs with subtype endpoints. -/
theorem exists_optimal_bipartite_finset_deletion (A : G.Subgraph)
    (hA : A.verts.Finite) :
    ∃ D : Finset (Sym2 A.verts), D.card = SimpleGraph.minEdgeDistToBipartite A ∧
      (A.coe.deleteEdges (D : Set (Sym2 A.verts))).IsBipartite := by
  obtain ⟨E, hE, hfinite, hcard, hB⟩ := exists_optimal_bipartite_deletion A hA
  obtain ⟨D, hD, hgraph⟩ := exists_subgraph_deletion_finset A hE hfinite
  exact ⟨D, hD.trans hcard, hgraph.symm ▸ hB⟩

/-- A finite subgraph satisfies the budget given by its original minimum distance. -/
theorem edgeBudget_minEdgeDistToBipartite (A : G.Subgraph) (hA : A.verts.Finite) :
    EdgeBudget A.coe (SimpleGraph.minEdgeDistToBipartite A) := by
  obtain ⟨D, hD, hB⟩ := exists_optimal_bipartite_finset_deletion A hA
  exact ⟨D, hD.le, hB⟩

/-- **Profile bridge.** The original maximum-distance hypothesis bounds the
finite deletion budget of every finite subgraph, not only induced subgraphs. -/
theorem edgeBudget_of_profile {f : ℕ → ℕ}
    (hprofile : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n)
    (A : G.Subgraph) (hA : A.verts.Finite) :
    EdgeBudget A.coe (f A.verts.ncard) := by
  obtain ⟨D, hD, hB⟩ := edgeBudget_minEdgeDistToBipartite A hA
  exact ⟨D, hD.trans ((minEdgeDistToBipartite_le_max A hA).trans
    (hprofile A.verts.ncard)), hB⟩

set_option backward.isDefEq.respectTransparency false in
/-- The requested bridge for finite induced subgraphs of the original graph. -/
theorem edgeBudget_induce_of_profile {f : ℕ → ℕ}
    (hprofile : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) (S : Finset V) :
    EdgeBudget (G.induce (S : Set V)) (f S.card) := by
  rw [SimpleGraph.induce_eq_coe_induce_top]
  simpa only [SimpleGraph.Subgraph.induce_verts, Set.ncard_coe_finset] using
    edgeBudget_of_profile hprofile ((⊤ : G.Subgraph).induce (S : Set V)) S.finite_toSet

/-- Budgets pull back along injective graph homomorphisms. Neither graph needs
finitely many vertices; only the deletion set is finite. -/
theorem EdgeBudget.of_injective_hom {W : Type v} {H : SimpleGraph W} {k : ℕ}
    (hbudget : EdgeBudget G k) (φ : H →g G) (hφ : Function.Injective φ) :
    EdgeBudget H k := by
  classical
  obtain ⟨D, hD, hB⟩ := hbudget
  let m : Sym2 W → Sym2 V := Sym2.map φ
  have hm : Function.Injective m := Sym2.map.injective hφ
  have hpre : (m ⁻¹' (D : Set (Sym2 V))).Finite :=
    Set.Finite.preimage hm.injOn D.finite_toSet
  refine ⟨hpre.toFinset, ?_, ?_⟩
  · calc
      hpre.toFinset.card = (m ⁻¹' (D : Set (Sym2 V))).ncard :=
        (Set.ncard_eq_toFinset_card _ hpre).symm
      _ ≤ (D : Set (Sym2 V)).ncard :=
        Set.ncard_le_ncard_of_injOn m (fun _ he => he) hm.injOn D.finite_toSet
      _ = D.card := Set.ncard_coe_finset D
      _ ≤ k := hD
  · apply SimpleGraph.Colorable.of_hom (G' := G.deleteEdges (D : Set (Sym2 V))) _ hB
    refine { toFun := φ, map_rel' := ?_ }
    intro x y hxy
    obtain ⟨hxy, hnot⟩ := SimpleGraph.deleteEdges_adj.mp hxy
    refine SimpleGraph.deleteEdges_adj.mpr ⟨φ.map_rel hxy, ?_⟩
    intro he
    apply hnot
    exact hpre.mem_toFinset.mpr he

/-- Stronger profile bridge: any finite graph admitting an injective homomorphism
into `G` satisfies the original budget at its own number of vertices. -/
theorem edgeBudget_of_profile_injective_hom {W : Type v} [Finite W]
    {H : SimpleGraph W} {f : ℕ → ℕ}
    (hprofile : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n)
    (φ : H →g G) (hφ : Function.Injective φ) : EdgeBudget H (f (Nat.card W)) := by
  let A : G.Subgraph := (⊤ : H.Subgraph).map φ
  have hA : A.verts.Finite := by
    exact (Set.finite_univ : (Set.univ : Set W).Finite).image φ
  have hcard : A.verts.ncard = Nat.card W := by
    change (φ '' (Set.univ : Set W)).ncard = Nat.card W
    rw [Set.ncard_image_of_injective _ hφ, Set.ncard_univ]
  let ψ : H →g A.coe :=
    { toFun := fun x => ⟨φ x, ⟨x, Set.mem_univ _, rfl⟩⟩
      map_rel' := by
        intro x y hxy
        exact ⟨x, y, hxy, rfl, rfl⟩ }
  have hψ : Function.Injective ψ := by
    intro x y hxy
    exact hφ (congrArg Subtype.val hxy)
  have hbudget := edgeBudget_of_profile hprofile A hA
  rw [hcard] at hbudget
  exact hbudget.of_injective_hom ψ hψ

/-- Embedding version of the finite injective-homomorphism bridge. -/
theorem edgeBudget_of_profile_embedding {W : Type v} [Finite W]
    {H : SimpleGraph W} {f : ℕ → ℕ}
    (hprofile : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) (φ : H ↪g G) :
    EdgeBudget H (f (Nat.card W)) :=
  edgeBudget_of_profile_injective_hom hprofile φ.toHom φ.injective

/-- The profile bound holds on every finite induced subgraph of any graph
injectively mapping into `G`; the source graph itself may be infinite. -/
theorem edgeBudget_induce_of_profile_injective_hom {W : Type v}
    {H : SimpleGraph W} {f : ℕ → ℕ}
    (hprofile : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n)
    (φ : H →g G) (hφ : Function.Injective φ) (S : Finset W) :
    EdgeBudget (H.induce (S : Set W)) (f S.card) := by
  let ψ : H.induce (S : Set W) →g G :=
    { toFun := fun x => φ x
      map_rel' := fun hxy => φ.map_rel hxy }
  have hψ : Function.Injective ψ := by
    intro x y hxy
    exact Subtype.ext (hφ hxy)
  simpa only [Nat.card_coe_set_eq, Set.ncard_coe_finset] using
    edgeBudget_of_profile_injective_hom hprofile ψ hψ

/-- In particular, finite induced subgraphs of `A.coe` inherit the bound.
There is no finiteness requirement on the ambient subgraph `A`. -/
theorem edgeBudget_induce_subgraph_of_profile {f : ℕ → ℕ}
    (hprofile : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n)
    (A : G.Subgraph) (S : Finset A.verts) :
    EdgeBudget (A.coe.induce (S : Set A.verts)) (f S.card) :=
  edgeBudget_induce_of_profile_injective_hom hprofile A.hom
    SimpleGraph.Subgraph.hom_injective S

end Erdos74Aux

/-- The divergent profile constructed above forces every satisfying graph to be
four-colorable, contradicting the required infinite chromatic number. -/
theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨V, G, hchrom, hprofile⟩ :=
    h Erdos74Aux.slowProfile Erdos74Aux.slowProfile_tendsto_atTop
  have hcolor : G.Colorable 4 := by
    apply Erdos74Aux.colorable_four_of_slowProfile G
    intro W _ H φ hφ
    exact Erdos74Aux.edgeBudget_of_profile_injective_hom hprofile φ hφ
  have hbound := hcolor.chromaticNumber_le
  simp [hchrom] at hbound
