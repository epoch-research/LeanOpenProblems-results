import Submission.HeavyCount
/-! Two finite selection bounds: averaging over vertex paintings and taking a
maximal conflict-free subfamily. -/
namespace TurEx.Link
open Finset Function
open scoped Classical

/-- Repainting an injective tuple as prescribed loses at most one tuple's
worth of color information. Double count over all global paintings. -/
theorem painting {W I α C : Type} [Fintype W] [Fintype I] [Fintype C] [Nonempty C]
    (S : Finset α) (p : α → I → W) (hi : ∀ a ∈ S, Injective (p a)) (role : I → C) :
    ∃ c : W → C, S.card ≤ Fintype.card (I → C) *
      (S.filter (fun a ↦ ∀ i, c (p a i) = role i)).card := by
  classical
  let U := (univ : Finset (W → C))
  let rel (a : α) (c : W → C) := ∀ i, c (p a i) = role i
  let b := Fintype.card (I → C)
  have per (a : α) (ha : a ∈ S) : U.card ≤ (U.filter (rel a)).card * b := by
    rw [show (U.filter (rel a)).card * b = ((U.filter (rel a)) ×ˢ (univ : Finset (I → C))).card by
      simp [b]]
    apply card_le_card_of_injOn (fun c : W → C ↦ (extend (p a) role c, c ∘ p a))
    · intro c _
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (hi a ha).extend_apply role c⟩, mem_univ _⟩
    · intro c _ d _ he
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
      funext w
      by_cases h : ∃ i, p a i = w
      · obtain ⟨i,rfl⟩ := h; exact congrFun h₂ i
      · simpa only [extend_apply' _ _ _ h] using congrFun h₁ w
  obtain ⟨c,_,hm⟩ := U.exists_max_image (fun c ↦ (S.filter (fun a ↦ rel a c)).card) univ_nonempty
  have hsum : ∑ a ∈ S, (U.filter (rel a)).card = ∑ d ∈ U, (S.filter (fun a ↦ rel a d)).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel
  refine ⟨c, Nat.le_of_mul_le_mul_left (c := U.card) ?_ (by exact Fintype.card_pos)⟩
  calc U.card * S.card = ∑ _ ∈ S, U.card := by simp [Nat.mul_comm]
       _ ≤ ∑ a ∈ S, (U.filter (rel a)).card * b := sum_le_sum per
       _ = (∑ d ∈ U, (S.filter (fun a ↦ rel a d)).card) * b := by rw [← sum_mul, hsum]
       _ ≤ (∑ _ ∈ U, (S.filter (fun a ↦ rel a c)).card) * b := Nat.mul_le_mul_right _ (sum_le_sum hm)
       _ = U.card * (b * (S.filter (fun a ↦ rel a c)).card) := by simp; ring

/-- A maximal separated subset covers the original set by its conflict neighborhoods. -/
theorem packing {α : Type} (S : Finset α) (r : α → α → Prop)
    (hr : ∀ a, r a a) (hsym : ∀ {a b}, r a b → r b a) {D : ℕ}
    (hc : ∀ a ∈ S, (S.filter (r a)).card ≤ D) :
    ∃ T ⊆ S, S.card ≤ T.card * D ∧ ∀ a ∈ T, ∀ b ∈ T, r a b → a = b := by
  classical
  let valid (T : Finset α) := ∀ a ∈ T, ∀ b ∈ T, r a b → a = b
  let U := S.powerset.filter valid
  have hu : ∅ ∈ U := by simp [U,valid]
  obtain ⟨T,hT,hm⟩ := U.exists_max_image card ⟨_,hu⟩
  obtain ⟨hsub,hv⟩ := mem_filter.mp hT
  replace hsub := mem_powerset.mp hsub
  refine ⟨T,hsub,Hvy.unionCount (fun a ↦ S.filter (r a)) ?_ (fun a ha ↦ hc a (hsub ha)),hv⟩
  intro b hb
  suffices H : ∃ a ∈ T, r a b by obtain ⟨a,ha,hab⟩ := H; exact ⟨a,ha, mem_filter.mpr ⟨hb,hab⟩⟩
  by_contra! hn
  have hn' : b ∉ T := fun hb ↦ hn b hb (hr b)
  have hnew : insert b T ∈ U := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hb hsub),?_⟩
    intro x hx y hy hxy
    by_cases h₁ : x = b <;> by_cases h₂ : y = b
    · exact h₁.trans h₂.symm
    · exact (hn y ((mem_insert.mp hy).resolve_left h₂) (h₁ ▸ hsym hxy)).elim
    · exact (hn x ((mem_insert.mp hx).resolve_left h₁) (h₂ ▸ hxy)).elim
    · exact hv x ((mem_insert.mp hx).resolve_left h₁) y ((mem_insert.mp hy).resolve_left h₂) hxy
  simpa [card_insert_of_notMem hn'] using hm _ hnew

end TurEx.Link
