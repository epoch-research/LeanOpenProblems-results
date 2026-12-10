import Submission.E713.PackCore

/-! # Union bounds for ordered triples drawn with replacement -/
namespace E713.Pack.Transport
open Finset
open scoped Classical
variable {α : Type*}

abbrev Triple (α : Type*) := α × α × α

def triples (S : Finset α) := S ×ˢ (S ×ˢ S)

theorem triples_card (S : Finset α) : (triples S).card = S.card^3 := by simp [triples]; ring

def anyOne (P : α → Prop) (t : Triple α) := P t.1 ∨ P t.2.1 ∨ P t.2.2

def anyPair (P : α → α → Prop) (t : Triple α) := P t.1 t.2.1 ∨ P t.1 t.2.2 ∨ P t.2.1 t.2.2

theorem cover_three (A B C S : Finset α) (h : ∀ t ∈ S, t ∈ A ∨ t ∈ B ∨ t ∈ C) :
    S.card ≤ A.card + B.card + C.card := by
  have sub : S ⊆ A ∪ (B ∪ C) := fun t ht => by simpa only [mem_union] using h t ht
  have h₁ := (card_le_card sub).trans (card_union_le ..); have h₂ := card_union_le B C; omega

theorem one_bound (S : Finset α) (P : α → Prop) :
    ((triples S).filter (anyOne P)).card ≤ 3*(S.filter P).card*S.card^2 := by
  let U := S.filter P
  have h := cover_three (U ×ˢ (S ×ˢ S)) (S ×ˢ (U ×ˢ S)) (S ×ˢ (S ×ˢ U))
    ((triples S).filter (anyOne P)) (by
      intro t ht
      obtain ⟨hm,h⟩ := mem_filter.mp ht
      obtain ⟨ha,hbc⟩ := mem_product.mp hm
      obtain ⟨hb,hc⟩ := mem_product.mp hbc
      rcases h with a|b|c
      · exact Or.inl (mem_product.mpr ⟨mem_filter.mpr ⟨ha,a⟩,hbc⟩)
      · exact Or.inr (Or.inl (mem_product.mpr ⟨ha,mem_product.mpr ⟨mem_filter.mpr ⟨hb,b⟩,hc⟩⟩))
      · exact Or.inr (Or.inr (mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,mem_filter.mpr ⟨hc,c⟩⟩⟩)))
  simp only [card_product] at h
  change _ ≤ 3*U.card*S.card^2
  nlinarith only [h]

theorem pair_bound (S : Finset α) (P : α → α → Prop) :
    ((triples S).filter (anyPair P)).card ≤ 3*((S ×ˢ S).filter fun p => P p.1 p.2).card*S.card := by
  let U := (S ×ˢ S).filter fun p => P p.1 p.2
  let T := triples S
  have h₁ : (T.filter fun t => P t.1 t.2.1).card ≤ (U ×ˢ S).card := by
    apply card_le_card_of_injOn (fun t : Triple α => ((t.1,t.2.1),t.2.2))
    · rintro ⟨a,b,c⟩ ht
      simp only [Finset.mem_coe,T,triples,mem_filter,mem_product] at ht
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ht.1.1,ht.1.2.1⟩,ht.2⟩,ht.1.2.2⟩
    · rintro ⟨a,b,c⟩ _ ⟨x,y,z⟩ _ he; simp only [Prod.mk.injEq] at he ⊢; tauto
  have h₂ : (T.filter fun t => P t.1 t.2.2).card ≤ (U ×ˢ S).card := by
    apply card_le_card_of_injOn (fun t : Triple α => ((t.1,t.2.2),t.2.1))
    · rintro ⟨a,b,c⟩ ht
      simp only [Finset.mem_coe,T,triples,mem_filter,mem_product] at ht
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ht.1.1,ht.1.2.2⟩,ht.2⟩,ht.1.2.1⟩
    · rintro ⟨a,b,c⟩ _ ⟨x,y,z⟩ _ he; simp only [Prod.mk.injEq] at he ⊢; tauto
  have h₃ : (T.filter fun t => P t.2.1 t.2.2).card ≤ (U ×ˢ S).card := by
    change ((S ×ˢ (S ×ˢ S)).filter fun t => P t.2.1 t.2.2).card ≤ _
    rw [filter_product_right (fun p : α × α => P p.1 p.2),card_product,card_product,mul_comm]
  have h := cover_three (T.filter fun t => P t.1 t.2.1) (T.filter fun t => P t.1 t.2.2)
    (T.filter fun t => P t.2.1 t.2.2) (T.filter (anyPair P)) (by
      intro t ht; obtain ⟨ht,h⟩ := mem_filter.mp ht
      rcases h with a|b|c
      · exact Or.inl (mem_filter.mpr ⟨ht,a⟩)
      · exact Or.inr (Or.inl (mem_filter.mpr ⟨ht,b⟩))
      · exact Or.inr (Or.inr (mem_filter.mpr ⟨ht,c⟩)))
  change _ ≤ 3*U.card*S.card
  rw [card_product] at h₁ h₂ h₃
  change ((triples S).filter (anyPair P)).card ≤ _ at h
  nlinarith only [h,h₁,h₂,h₃]

end E713.Pack.Transport
