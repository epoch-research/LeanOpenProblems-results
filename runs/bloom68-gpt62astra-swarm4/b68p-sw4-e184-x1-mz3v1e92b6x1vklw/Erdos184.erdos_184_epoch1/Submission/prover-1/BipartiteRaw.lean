import Submission.BipartiteEven
import Submission.ParityForest

/-! # Bipartite graphs partition into at most `2n` cycles and edges

To reach the even-degree hypothesis, set aside at most `n` forest edges. We
include direct graph-family bookkeeping to make this statement independent of
any particular cost API.
-/

namespace EG
open SimpleGraph FormalOrbitGraph Equiv Equiv.Perm

namespace BipBook

set_option linter.style.openClassical false
open scoped Classical

variable {V : Type*} [Fintype V]

private def liftSG {G H : SimpleGraph V} (h : H ≤ G) (X : H.Subgraph) : G.Subgraph where
  verts := X.verts
  Adj := X.Adj
  adj_sub ha := h (X.adj_sub ha)
  edge_vert := X.edge_vert
  symm := X.symm

private def Counts (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ D : Finset G.Subgraph, (∀ X ∈ D,
    (X.coe.Connected ∧ (∀ v, Nat.card (X.coe.neighborSet v) = 2)) ∨ Nat.card X.coe.edgeSet = 1) ∧
    G.IsDecomposition D ∧ D.card ≤ k

omit [Fintype V] in
private lemma lift_coe_dis {G H : SimpleGraph V} (h : H ≤ G) (D : Finset H.Subgraph)
    (hd : H.IsDecomposition D) :
    Set.PairwiseDisjoint (↑(D.image (liftSG h)) : Set G.Subgraph) (·.edgeSet) := by
  intro X hx Y hy hxy
  obtain ⟨X', hX', rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨Y', hY', rfl⟩ := Finset.mem_image.mp hy
  exact hd.1 hX' hY' (fun he => hxy (congrArg _ he))

omit [Fintype V] in
private lemma lift_cover {G H : SimpleGraph V} (h : H ≤ G) (D : Finset H.Subgraph)
    (hd : H.IsDecomposition D) :
    (⋃ X ∈ D.image (liftSG h), X.edgeSet) = H.edgeSet := by
  rw [← hd.2]
  ext e
  simp only [Set.mem_iUnion, exists_prop, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨X, hX, rfl⟩, he⟩
    exact ⟨X, hX, he⟩
  · rintro ⟨X, hX, he⟩
    exact ⟨_, ⟨X,hX,rfl⟩, he⟩

omit [Fintype V] in
private lemma unionCount {G H : SimpleGraph V} {a b : ℕ} (dd : Disjoint G H)
    (hG : Counts G a) (hH : Counts H b) : Counts (G ⊔ H) (a+b) := by
  obtain ⟨D, hD, hd, ld⟩ := hG
  obtain ⟨T, hT, ht, lt⟩ := hH
  let A := D.image (liftSG (show G ≤ G ⊔ H from le_sup_left))
  let B := T.image (liftSG (show H ≤ G ⊔ H from le_sup_right))
  refine ⟨A ∪ B, ?_, ⟨?_, ?_⟩, (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_image_le.trans ld) (Finset.card_image_le.trans lt))⟩
  · intro X hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨Y, hy, rfl⟩ := Finset.mem_image.mp h
      exact hD Y hy
    · obtain ⟨Y, hy, rfl⟩ := Finset.mem_image.mp h
      exact hT Y hy
  · rw [Finset.coe_union]
    apply Set.PairwiseDisjoint.union (lift_coe_dis _ _ hd) (lift_coe_dis _ _ ht)
    intro X hx Y hy _
    obtain ⟨X, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨Y, _, rfl⟩ := Finset.mem_image.mp hy
    exact (disjoint_edgeSet.mpr dd).mono X.edgeSet_subset Y.edgeSet_subset
  · rw [Finset.set_biUnion_union, lift_cover _ D hd, lift_cover _ T ht, edgeSet_sup]

private theorem allSingles (G : SimpleGraph V) : Counts G G.edgeFinset.card := by
  refine ⟨orbitFamily G 1, ?_, isDecomposition_orbitFamily _ _, ?_⟩
  · intro X hX
    right
    obtain ⟨q, rfl⟩ := mem_orbitFamily.mp hX
    obtain ⟨e, rfl⟩ := Quotient.mk_surjective q
    have hsingleton : (orbitSubgraph G 1 (orbitOf 1 e)).edgeSet = {e.val} := by
      ext a
      rw [mem_orbitSubgraph_edgeSet, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact congrArg Subtype.val (sameCycle_one.mp (Quotient.exact hj))
      · rintro rfl
        exact ⟨_, rfl, rfl⟩
    let X := orbitSubgraph G 1 (orbitOf 1 e)
    have hh := congrArg Set.ncard X.image_coe_edgeSet_coe
    rw [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective), hsingleton, Set.ncard_singleton] at hh
    rw [Nat.card_coe_set_eq]
    exact hh
  · rw [card_orbitFamily]
    exact (FormalSplit.orbitCount_le_card _).trans_eq (Nat.card_eq_fintype_card.trans card_edgeSet)

private theorem natRegular {U : Type*} {G : SimpleGraph U} [i : G.LocallyFinite]
    {d : ℕ} (h : ∀ v, Nat.card (G.neighborSet v) = d) : G.IsRegularOfDegree d :=
  fun v => (@SimpleGraph.card_neighborSet_eq_degree U G v (i v)).symm.trans
    ((@Nat.card_eq_fintype_card _ (i v)).symm.trans (h v))

end BipBook

open scoped Classical in
theorem bipartite_decomposition {V : Type*} [Fintype V] (G : SimpleGraph V) (colour : V → Bool)
    (hc : ∀ u v, G.Adj u v → colour u ≠ colour v) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D,
      (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      G.IsDecomposition D ∧ D.card ≤ 2 * Fintype.card V := by
  obtain ⟨H, K, hG, hd, he, hk⟩ := exists_even_remainder G
  have hle : H ≤ G := hG ▸ le_sup_left
  obtain ⟨D, hD, hdec, hcard⟩ := bipartite_even_decomposition H colour
    (fun u v h => hc u v (hle h)) he
  have hp := BipBook.unionCount hd
    ⟨D, fun X hx => Or.inl ⟨(hD X hx).1, fun v => by rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]; exact (hD X hx).2 v⟩, hdec, hcard⟩ (BipBook.allSingles K)
  rw [hG] at hp
  obtain ⟨D', hD', hdec', hcard'⟩ := hp
  refine ⟨D', ?_, hdec', by omega⟩
  intro X hx
  rcases hD' X hx with ⟨hC, hr⟩ | h
  · exact Or.inl ⟨hC, @BipBook.natRegular _ _ _ _ hr⟩
  · exact Or.inr (by rw [← card_edgeSet, ← Nat.card_eq_fintype_card]; exact h)

end EG
