import FormalConjecturesUtil

/-!
# Packing a finite set with few ordered conflicts

Apply Turán's theorem to the graph whose edges are the *nonconflicting* distinct pairs.
The ordered pairs missing from this graph consist of the diagonal and the ordered
conflicts, even if the conflict relation itself has loops.
-/

namespace Erdos970.Research.Brun.Pack
open Finset

variable {α : Type*}

/-- Each conflict on distinct sites is counted in both orders for symmetric `R`. -/
def orderedConflictCount (S : Finset α) (R : α → α → Prop) [DecidableEq α] [DecidableRel R] : ℕ :=
  ((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ R p.1 p.2).card

theorem orderedConflictCount_eq_offDiag (S : Finset α) (R : α → α → Prop)
    [DecidableEq α] [DecidableRel R] :
    orderedConflictCount S R = (S.offDiag.filter fun p => R p.1 p.2).card := by
  unfold orderedConflictCount
  congr 1
  ext p
  simp [and_assoc]

private theorem ordered_pair_partition (S : Finset α) (R : α → α → Prop)
    [DecidableEq α] [DecidableRel R] :
    orderedConflictCount S (fun x y => ¬ R x y) + (S.card + orderedConflictCount S R) =
      S.card ^ 2 := by
  simp only [orderedConflictCount_eq_offDiag]
  have h := S.offDiag.card_filter_add_card_filter_not (fun p => R p.1 p.2)
  have h' := card_union_of_disjoint (disjoint_diag_offDiag S)
  rw [diag_union_offDiag, card_product, ← sq, diag_card] at h'
  omega

/-- The simple Turán inequality, with `b` denoting the number of ordered non-adjacencies
(including the diagonal). This multiplication form also covers an empty vertex set. -/
private theorem card_sq_le_cliqueNum_mul {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {b : ℕ}
    (hcount : 2 * G.edgeFinset.card + b = (Fintype.card V) ^ 2) :
    (Fintype.card V) ^ 2 ≤ G.cliqueNum * b := by
  have cf : G.CliqueFree (G.cliqueNum + 1) := by
    intro K hK
    exact Nat.not_succ_le_self _ (hK.card_eq.ge.trans hK.isClique.card_le_cliqueNum)
  have he : G.edgeFinset.card ≤ (SimpleGraph.turanGraph (Fintype.card V) G.cliqueNum).edgeFinset.card := by
    rw [SimpleGraph.card_edgeFinset_turanGraph]
    exact cf.card_edgeFinset_le
  have ht := (Nat.mul_le_mul_left (2 * G.cliqueNum) he).trans SimpleGraph.mul_card_edgeFinset_turanGraph_le
  cases hr : G.cliqueNum with
  | zero =>
    rw [hr, Nat.zero_add, SimpleGraph.cliqueFree_one, ← Fintype.card_eq_zero_iff] at cf
    simp [cf]
  | succ r =>
    rw [hr, Nat.succ_sub_one] at ht
    nlinarith only [ht, congrArg ((r + 1) * ·) hcount]

/-- Counting a predicate on pairs in the product of the member subtypes is the same as
filtering `S ×ˢ S` itself. -/
private theorem card_filter_subtype_prod (S : Finset α) (P : α × α → Prop) [DecidablePred P] :
    (univ.filter fun p : S × S => P (p.1, p.2)).card = ((S ×ˢ S).filter P).card := by
  let i : S ↪ α := Function.Embedding.subtype (· ∈ S)
  have he : (univ : Finset (S × S)).map (i.prodMap i) = S ×ˢ S := by
    change (S.attach ×ˢ S.attach).map (i.prodMap i) = _
    simp only [prodMap_map_product, i, attach_map_val]
  rw [← he, filter_map, card_map]
  rfl

/-- **Finite packing bound.** There is a conflict-free `T ⊆ S` with
`|S|² ≤ |T| (|S| + E)`, where `E` counts ordered conflicts on unequal sites. -/
theorem pack_clique (S : Finset α) (R : α → α → Prop) [DecidableEq α] [DecidableRel R]
    (hsymm : ∀ ⦃x y⦄, R x y → R y x) :
    ∃ T ⊆ S, (T : Set α).Pairwise (fun x y => ¬ R x y) ∧
      S.card ^ 2 ≤ T.card * (S.card + orderedConflictCount S R) := by
  classical
  let G : SimpleGraph S := {
    Adj x y := (x : α) ≠ y ∧ ¬ R x y
    symm := ⟨fun _ _ h => ⟨h.1.symm, fun hyx => h.2 (hsymm hyx)⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  have he : 2 * G.edgeFinset.card = orderedConflictCount S (fun x y => ¬ R x y) := by
    rw [G.two_mul_card_edgeFinset]
    exact card_filter_subtype_prod S (fun p => p.1 ≠ p.2 ∧ ¬ R p.1 p.2)
  have hcount : 2 * G.edgeFinset.card + (S.card + orderedConflictCount S R) = (Fintype.card S) ^ 2 := by
    rw [he, Fintype.card_coe]
    exact ordered_pair_partition S R
  obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
  refine ⟨K.map (Function.Embedding.subtype _), fun _ h => K.property_of_mem_map_subtype h, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    exact (hK.isClique hu hv (ne_of_apply_ne _ hxy)).2
  · rw [card_map, hK.card_eq]
    simpa only [Fintype.card_coe] using card_sq_le_cliqueNum_mul G hcount

/-- The same packing estimate with real counts, for composing with analytic bounds. -/
theorem pack_clique_real (S : Finset α) (R : α → α → Prop) [DecidableEq α] [DecidableRel R]
    (hsymm : ∀ ⦃x y⦄, R x y → R y x) :
    ∃ T ⊆ S, (T : Set α).Pairwise (fun x y => ¬ R x y) ∧
      (S.card : ℝ) ^ 2 ≤ (T.card : ℝ) * (S.card + (orderedConflictCount S R : ℝ)) := by
  obtain ⟨T, hTS, hT, h⟩ := pack_clique S R hsymm
  exact ⟨T, hTS, hT, by exact_mod_cast h⟩

end Erdos970.Research.Brun.Pack
