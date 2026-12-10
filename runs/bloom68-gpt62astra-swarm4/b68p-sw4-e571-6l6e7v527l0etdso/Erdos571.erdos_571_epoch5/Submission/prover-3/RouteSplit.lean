import Submission.Routes

/-! # Splitting light routes at a prescribed interior vertex -/

namespace Erdos571.Routes

open Finset

variable {V : Type*} {G : SimpleGraph V} {j B M : ℕ}
variable {P : Finset (Route V j)} {F : (i : ℕ) → Finset (Route V i)}

private def cutSuffix (p : Route V j) (i : Fin (j + 1)) : Route V (j - i.val) :=
  seg p i.val (j - i.val) (by have := i.isLt; omega)

private lemma cutSuffix_mem {p : Route V j} (hp : Light F (j - 1) p)
    (i : Fin (j + 1)) (h₀ : 0 < i.val) (hⱼ : i.val < j) :
    cutSuffix p i ∈ fiber (F (j - i.val)) (p i) (last p) := by
  apply (mem_fiber _ _ _ _).mpr
  refine ⟨hp _ (by omega) (by omega) _ _, rfl, ?_⟩
  apply congrArg p
  exact Fin.ext (Nat.add_sub_of_le (Nat.le_of_lt hⱼ))

private lemma eq_at_of_cutSuffix_eq {p q : Route V j} (i : Fin (j + 1))
    (he : cutSuffix p i = cutSuffix q i) (k : Fin (j + 1)) (hik : i.val ≤ k.val) :
    p k = q k := by
  have h := congrFun he ⟨k.val - i.val, by have := k.isLt; omega⟩
  simpa only [cutSuffix, seg_apply, Nat.add_sub_of_le hik] using h

open scoped Classical in
/-- A route pinned at an interior position injects into the product of two smaller fibers. -/
private lemma pinned_le (hP : ∀ p ∈ P, Valid G p ∧ Light F (j - 1) p)
    (hF : ∀ i, 1 ≤ i → i ≤ j - 1 → Bounded (F i) B)
    (i : Fin (j + 1)) (h₀ : 0 < i.val) (hⱼ : i.val < j) (x z y : V) :
    ((fiber P x y).filter fun p ↦ p i = z).card ≤ B ^ 2 := by
  let left (p : Route V j) := seg p 0 i.val (by omega)
  let A := fiber (F i.val) x z
  let C := fiber (F (j - i.val)) z y
  calc
    _ ≤ (A ×ˢ C).card := by
      apply card_le_card_of_injOn (fun p : Route V j ↦ (left p, cutSuffix p i))
      · intro p hp
        obtain ⟨hp, hz⟩ := mem_filter.mp hp
        obtain ⟨hpP, hx, hy⟩ := (mem_fiber _ _ _ _).mp hp
        have hl := (hP p hpP).2
        apply mem_product.mpr
        constructor
        · apply (mem_fiber _ _ _ _).mpr
          refine ⟨hl _ (by omega) (by omega) 0 (by omega), hx, ?_⟩
          simpa only [left, last, seg_apply, Fin.val_last, Nat.zero_add] using hz
        · simpa only [C, hz, hy] using cutSuffix_mem hl i h₀ hⱼ
      · intro p _ q _ he
        funext k
        by_cases hk : k.val ≤ i.val
        · have h := congrFun (congrArg Prod.fst he) (⟨k.val, by omega⟩ : Fin (i.val + 1))
          simpa only [left, seg_apply, Nat.zero_add] using h
        · exact eq_at_of_cutSuffix_eq i (congrArg Prod.snd he) k (by omega)
    _ = A.card * C.card := card_product _ _
    _ ≤ B ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (hF _ (by omega) (by omega) x z) (hF _ (by omega) (by omega) z y)

/-- A large fiber contains a valid route whose interior misses any set of at most `M` vertices. -/
theorem avoids_of_large_fiber (hj : 2 ≤ j)
    (hP : ∀ p ∈ P, Valid G p ∧ Light F (j - 1) p)
    (hF : ∀ i, 1 ≤ i → i ≤ j - 1 → Bounded (F i) B)
    {x y : V} (hlarge : M * (j + 1) * B ^ 2 < (fiber P x y).card) :
    Avoids (j := j) G M x y := by
  classical
  intro S hS
  by_contra hn
  let I := univ.filter fun i : Fin (j + 1) ↦ 1 ≤ i.val ∧ i.val ≤ j - 1
  let bad (t : V × Fin (j + 1)) := (fiber P x y).filter fun p ↦ p t.2 = t.1
  have cover : fiber P x y ⊆ (S ×ˢ I).biUnion bad := by
    intro p hp
    have hit : ∃ i : Fin (j + 1), 0 < i.val ∧ i.val < j ∧ p i ∈ S := by
      by_contra hmiss
      obtain ⟨hpP, hx, hy⟩ := (mem_fiber _ _ _ _).mp hp
      exact hn ⟨p, (hP p hpP).1, hx, hy, fun i hi hij his ↦ hmiss ⟨i, hi, hij, his⟩⟩
    obtain ⟨i, h₀, hⱼ, his⟩ := hit
    have hi : i ∈ I := mem_filter.mpr ⟨mem_univ _, h₀, by omega⟩
    exact mem_biUnion.mpr ⟨(p i, i), mem_product.mpr ⟨his, hi⟩, mem_filter.mpr ⟨hp, rfl⟩⟩
  have hc (t : V × Fin (j + 1)) (ht : t ∈ S ×ˢ I) : (bad t).card ≤ B ^ 2 := by
    obtain ⟨_, h₀, hi⟩ := mem_filter.mp (mem_product.mp ht).2
    have hj' : j - 1 < j := by omega
    exact pinned_le hP hF t.2 h₀ (hi.trans_lt hj') x t.1 y
  have hI : I.card ≤ j + 1 := by
    simpa only [Fintype.card_fin] using I.card_le_univ
  apply hlarge.not_ge
  calc
    (fiber P x y).card ≤ ((S ×ˢ I).biUnion bad).card := card_le_card cover
    _ ≤ (S ×ˢ I).card * B ^ 2 := card_biUnion_le_card_mul _ bad _ hc
    _ ≤ M * (j + 1) * B ^ 2 := by
      rw [card_product]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hS hI)

open scoped Classical in
/-- With both the first and second vertices fixed, the suffix determines the whole route. -/
theorem first_second_last_le (hj : 2 ≤ j)
    (hP : ∀ p ∈ P, Valid G p ∧ Light F (j - 1) p)
    (hF : ∀ i, 1 ≤ i → i ≤ j - 1 → Bounded (F i) B) (x w y : V) :
    (P.filter fun p ↦ first p = x ∧ p ⟨1, by omega⟩ = w ∧ last p = y).card ≤ B := by
  let i : Fin (j + 1) := ⟨1, by omega⟩
  calc
    _ ≤ (fiber (F (j - 1)) w y).card := by
      apply card_le_card_of_injOn (fun p : Route V j ↦ cutSuffix p i)
      · intro p hp
        obtain ⟨hpP, _, hw, hy⟩ := mem_filter.mp hp
        change p i = w at hw
        have hs := cutSuffix_mem (hP p hpP).2 i Nat.zero_lt_one (by change 1 < j; omega)
        rw [hw, hy] at hs
        exact hs
      · intro p hp q hq he
        funext k
        by_cases hk : k = 0
        · subst k
          exact (mem_filter.mp hp).2.1.trans (mem_filter.mp hq).2.1.symm
        · apply eq_at_of_cutSuffix_eq i he k
          have hk' : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
          change 1 ≤ k.val
          omega
    _ ≤ B := hF _ (by omega) le_rfl w y

end Erdos571.Routes
