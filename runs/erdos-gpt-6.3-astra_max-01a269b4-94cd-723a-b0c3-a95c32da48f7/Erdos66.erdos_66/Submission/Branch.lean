import Submission.TreeBase

/-! # Counting branches by conditioning on the first digit -/
namespace Erdos66.Book
open Finset

/-- Once a digit is fixed, it can be dropped from every predecessor set. -/
private lemma Branch.fix_digit {B : Book} {I : Finset ℕ} {i : ℕ} {E : ℤ → Prop} {w : ℕ → ℕ}
    (h : B.Branch (insert i I) E w) (d : ZMod (B.D i)) :
    B.Branch I (fun x ↦ E x ∧ (x : ZMod (B.D i)) = d) w := by
  intro j hj z
  -- Use a representative that also has digit `d`, if the prefix admits one.
  by_cases he : ∃ y : ℤ, (y : ZMod (B.D i)) = d ∧ B.Same (B.pred I j) y z
  · obtain ⟨y, hy, hyz⟩ := he
    obtain ⟨S, hcard, hS⟩ := h j (mem_insert_of_mem hj) y
    refine ⟨S, hcard, ?_⟩
    intro x hx hxz
    apply hS x hx.1
    intro k hk
    obtain ⟨hk, hr⟩ := mem_filter.mp hk
    rcases mem_insert.mp hk with rfl | hk
    · exact hx.2.trans hy.symm
    · have hk' : k ∈ B.pred I j := mem_filter.mpr ⟨hk, hr⟩
      exact (hxz k hk').trans (hyz k hk').symm
  · exact ⟨∅, by simp, fun x hx hxz ↦ (he ⟨x, hx.2, hxz⟩).elim⟩

theorem branch_card {B : Book} {I : Finset ℕ} {E : ℤ → Prop} {w : ℕ → ℕ}
    (h : B.Branch I E w) (s : Finset ℤ) (hs : ∀ x ∈ s, E x)
    (inj : ∀ x ∈ s, ∀ y ∈ s, B.Same I x y → x = y) : s.card ≤ ∏ i ∈ I, w i := by
  induction I using Finset.induction_on_min_value B.rank generalizing E s with
  | empty =>
    rw [prod_empty]
    exact card_le_one.mpr fun x hx y hy ↦ inj x hx y hy (by simp [Same])
  | insert i I hi hr ih =>
    -- A minimum-rank digit has no predecessors, so one set covers all of `s`.
    obtain ⟨S, hcard, hS⟩ := h i (mem_insert_self i I) 0
    have hmap : Set.MapsTo (fun x : ℤ ↦ (x : ZMod (B.D i))) s S := by
      intro x hx
      apply hS x (hs x hx)
      intro j hj
      obtain ⟨hj, hlt⟩ := mem_filter.mp hj
      rcases mem_insert.mp hj with rfl | hj
      · exact (lt_irrefl _ hlt).elim
      · exact (not_lt_of_ge (hr j hj) hlt).elim
    rw [prod_insert hi, card_eq_sum_card_fiberwise hmap]
    refine le_trans ?_ (Nat.mul_le_mul_right _ hcard)
    refine sum_le_card_nsmul _ _ _ fun d _ ↦ ih (h.fix_digit d) _ ?_ ?_
    · intro x hx
      obtain ⟨hx, hd⟩ := mem_filter.mp hx
      exact ⟨hs x hx, hd⟩
    · intro x hx y hy hxy
      obtain ⟨hx, hxd⟩ := mem_filter.mp hx
      obtain ⟨hy, hyd⟩ := mem_filter.mp hy
      apply inj x hx y hy
      rw [Same, forall_mem_insert]
      exact ⟨hxd.trans hyd.symm, hxy⟩

theorem branch_image {α : Type} [DecidableEq α] {B : Book} {I : Finset ℕ} {E : ℤ → Prop}
    {w : ℕ → ℕ} (h : B.Branch I E w) (s : Finset ℤ) (hs : ∀ x ∈ s, E x) (f : ℤ → α)
    (hf : ∀ x y, B.Same I x y → f x = f y) : (s.image f).card ≤ ∏ i ∈ I, w i := by
  have surj : Set.SurjOn f s (s.image f) := surjOn_iff_subset_image.mpr (Subset.refl _)
  obtain ⟨t, sub, hinj, himage⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ surj
  rw [← himage, card_image_of_injOn hinj]
  exact branch_card h t (fun x hx ↦ hs x (sub hx))
    (fun x hx y hy hxy ↦ hinj hx hy (hf x y hxy))

theorem Branch.restrict {B : Book} {I J : Finset ℕ} {E : ℤ → Prop} {w : ℕ → ℕ}
    (h : B.Branch I E w) (sub : J ⊆ I) (closed : ∀ i ∈ J, B.pred I i ⊆ J) :
    B.Branch J E w := by
  intro i hi z
  obtain ⟨S, hcard, hS⟩ := h i (sub hi) z
  refine ⟨S, hcard, fun x hx hsame ↦ hS x hx ?_⟩
  intro j hj
  exact hsame j (mem_filter.mpr ⟨closed i hi hj, (mem_filter.mp hj).2⟩)

end Erdos66.Book
