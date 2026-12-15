import FormalConjecturesUtil

/-!
# Counting projections and their collisions
-/
namespace Erdos478
open Finset
variable {α β : Type*} {P : α → Prop} {Q : β → Prop} {m n : ℕ}

/-- Every finite subset of the indicated set has at most `n` elements. -/
def Cap (P : α → Prop) (n : ℕ) : Prop := ∀ s : Finset α, (∀ a ∈ s, P a) → #s ≤ n

namespace Cap

lemma mono (h : Cap P n) (hn : n ≤ m) : Cap P m := fun s hs => (h s hs).trans hn

lemma of_imp {R : α → Prop} (h : Cap P n) (hi : ∀ a, R a → P a) : Cap R n :=
  fun s hs => h s fun a ha => hi a (hs a ha)

lemma unique (h : ∀ a b, P a → P b → a = b) : Cap P 1 :=
  fun _ hs => card_le_one.mpr fun a ha b hb => h a b (hs a ha) (hs b hb)

lemma empty (h : ∀ a, ¬ P a) : Cap P n := by
  intro s hs
  rw [eq_empty_of_forall_notMem (s := s) (fun a ha => h a (hs a ha)), card_empty]
  exact Nat.zero_le _

lemma mem (S : Finset α) : Cap (fun a => a ∈ S) #S := fun _ hs => card_le_card (fun _ ha => hs _ ha)

lemma of_finset {S : Finset α} (h : #S ≤ n) (hi : ∀ a, P a → a ∈ S) : Cap P n :=
  ((mem S).mono h).of_imp hi

lemma inj (f : α → β) (hq : Cap Q n) (hm : ∀ x, P x → Q (f x))
    (hi : ∀ a b, P a → P b → f a = f b → a = b) : Cap P n := by
  classical
  intro s hs
  rw [← (card_image_iff (f := f) (s := s)).mpr (fun a ha b hb => hi a b (hs a ha) (hs b hb))]
  apply hq
  simp only [mem_image, forall_exists_index, and_imp]
  rintro _ x hx rfl
  exact hm x (hs x hx)

lemma split (f : α → β) (hq : Cap Q m) (hm : ∀ x, P x → Q (f x))
    (hf : ∀ y, Q y → Cap (fun x => P x ∧ f x = y) n) : Cap P (m*n) := by
  classical
  intro s hs
  have he : #(s.image f) ≤ m := by
    apply hq
    simp only [mem_image, forall_exists_index, and_imp]
    rintro _ x hx rfl
    exact hm x (hs x hx)
  rw [Nat.mul_comm]
  refine (card_le_mul_card_image (f := f) s n ?_).trans (Nat.mul_le_mul_left _ he)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact hf _ (hm x (hs x hx)) _ fun a ha => ⟨hs _ (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩

lemma prod (hp : Cap P m) (hq : Cap Q n) : Cap (fun x : α × β => P x.1 ∧ Q x.2) (m*n) := by
  refine split Prod.fst hp (fun _ h => h.1) ?_
  intro a _
  exact inj Prod.snd hq (fun _ h => h.1.2) fun _ _ h h' e => Prod.ext (h.2.trans h'.2.symm) e

lemma disj {R : α → Prop} (hp : Cap P m) (hr : Cap R n) : Cap (fun a => P a ∨ R a) (m+n) := by
  classical
  intro s hs
  rw [← card_filter_add_card_filter_not P]
  exact Nat.add_le_add (hp _ fun _ ha => (mem_filter.mp ha).2)
    (hr _ fun a ha => (hs a (mem_filter.mp ha).1).resolve_left (mem_filter.mp ha).2)

lemma witness (hq : Cap Q m) (R : α → β → Prop) (hf : ∀ y, Q y → Cap (fun x => R x y) n) :
    Cap (fun x => ∃ y, Q y ∧ R x y) (m*n) := by
  have ht : Cap (fun p : α × β => Q p.2 ∧ R p.1 p.2) (m*n) := by
    refine split Prod.snd hq (fun _ h => h.1) ?_
    intro y hy
    refine inj Prod.fst (hf y hy) ?_ (fun _ _ h h' e => Prod.ext e (h.2.trans h'.2.symm))
    rintro ⟨x,z⟩ ⟨⟨_,hx⟩,rfl⟩
    exact hx
  classical
  intro s hs
  rcases isEmpty_or_nonempty β with h|h
  · exact (Cap.empty (P := fun x => ∃ y, Q y ∧ R x y)
      (fun _ h => h.elim fun b _ => isEmptyElim b)) s hs
  choose! g hg using hs
  exact (card_le_card_of_injOn (t := s.image (fun x => (x, g x))) (fun x => (x,g x))
    (fun _ hx => mem_image_of_mem _ hx) (fun _ _ _ _ e => (Prod.mk.inj e).1)).trans
    (ht _ fun p hp => by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      exact hg x hx)

lemma univ_fin (n : ℕ) : Cap (fun _ : Fin n => True) n := by
  intro s _
  simpa using card_le_univ s

lemma lt (n : ℕ) : Cap (fun a : ℕ => a < n) n :=
  of_finset (S := range n) (le_of_eq (card_range n)) (fun _ ha => mem_range.mpr ha)

end Cap

section
variable [DecidableEq β]

/-- Ordered coincidences of the given map on `S`. -/
def coll (S : Finset α) (f : α → β) : Finset (α × α) :=
  (S ×ˢ S).filter fun p => f p.1 = f p.2

lemma mem_coll {S : Finset α} {f : α → β} {x : α × α} :
    x ∈ coll S f ↔ x.1 ∈ S ∧ x.2 ∈ S ∧ f x.1 = f x.2 := by
  simp [coll, and_assoc]

lemma collision_sq (S : Finset α) (f : α → β) : (#S)^2 ≤ #(S.image f) * #(coll S f) := by
  have hc : #(coll S f) = ∑ b ∈ S.image f, (#{a ∈ S | f a = b})^2 := by
    have hm : Set.MapsTo (fun x : α × α => f x.1) (coll S f) (S.image f) :=
      fun _ hx => mem_image_of_mem f (mem_coll.mp hx).1
    rw [card_eq_sum_card_fiberwise hm]
    refine sum_congr rfl ?_
    intro b _
    rw [sq, ← card_product]
    congr 1
    ext p
    simp only [mem_filter, mem_coll, mem_product]
    grind
  rw [hc]
  have h := sum_mul_sq_le_sq_mul_sq (S.image f) (fun _ => (1:ℕ)) (fun b => #{a ∈ S | f a = b})
  simpa only [one_mul, one_pow, sum_const, smul_eq_mul, Nat.mul_one,
    ← card_eq_sum_card_image f S] using h

end
end Erdos478
