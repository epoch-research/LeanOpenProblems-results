import Submission.LatinBase

/-! # Cleaning labels in a nearly Latin permutation system -/

namespace Erdos713.Latin

open Finset

variable {X : Type*} [Fintype X]

/-- Count the labels above a positive threshold by charging each one `T`. -/
private theorem card_light (w : X → ℕ) {T : ℕ} (hT : 0 < T)
    (hw : 100 * (∑ s, w s) ≤ Fintype.card X * T) :
    99 * Fintype.card X ≤ 100 * (univ.filter fun s => w s ≤ T).card := by
  classical
  let S := univ.filter fun s => w s ≤ T
  have hbad : Sᶜ.card * T ≤ ∑ s, w s := calc
    _ ≤ ∑ s ∈ Sᶜ, w s := card_nsmul_le_sum _ w _ fun s hs =>
      le_of_lt (by simpa [S] using hs)
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hsmall : 100 * Sᶜ.card ≤ Fintype.card X := by
    apply Nat.le_of_mul_le_mul_right (c := T) _ hT
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 100 hbad).trans hw
  have hcard := card_add_card_compl S
  change 99 * Fintype.card X ≤ 100 * S.card
  omega

/-- After discarding at most one percent of the labels, distinct surviving labels
have permutations that disagree on at least three quarters of the rows, and both
individual errors are small. The routing error `E` is used only through its total. -/
theorem exists_clean_labels [Nonempty X] (p : X → Equiv.Perm X) (ok : X → Finset X)
    (hv : Valid p ok) (E : X → ℕ) {h : ℕ} (hh : holes ok ≤ h) (hσ : selfErr p ≤ 4 * h)
    (hE : (∑ s, E s) ≤ 39 * Fintype.card X * h) (hd : 10 ^ 14 * h ≤ Fintype.card X ^ 2) :
    ∃ S : Finset X, 99 * Fintype.card X ≤ 100 * S.card ∧
      (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 3 * Fintype.card X ≤ 4 * dh (p s) (p t)) ∧
      (∀ s ∈ S, 10000 * dh (p s * p s) 1 ≤ Fintype.card X) ∧
      (∀ s ∈ S, 1000000 * E s ≤ Fintype.card X ^ 2) := by
  classical
  let n := Fintype.card X
  have hn : 0 < n := Fintype.card_pos
  -- Put all three defects on the same scale. Two survivors miss at most n/4 rows together.
  let a (s : X) := 8 * (ok s)ᶜ.card + 10000 * dh (p s * p s) 1
  let w (s : X) := a s * n + 1000000 * E s
  let S := univ.filter fun s => w s ≤ n ^ 2
  have hsum : 100 * (∑ s, w s) ≤ n * n ^ 2 := calc
    _ = 100 * ((8 * holes ok + 10000 * selfErr p) * n + 1000000 * ∑ s, E s) := by
      simp only [w, a, sum_add_distrib, ← sum_mul, ← mul_sum, holes, selfErr]
    _ ≤ 100 * ((8 * h + 10000 * (4 * h)) * n + 1000000 * (39 * n * h)) := by gcongr
    _ ≤ n * (10 ^ 14 * h) := by ring_nf; omega
    _ ≤ _ := Nat.mul_le_mul_left n hd
  have good {s : X} (hs : s ∈ S) : a s ≤ n ∧ 1000000 * E s ≤ n ^ 2 := by
    have hw : w s ≤ n ^ 2 := (mem_filter.mp hs).2
    have ha : a s * n ≤ n * n := (Nat.le_add_right _ _).trans (by simpa only [pow_two] using hw)
    exact ⟨Nat.le_of_mul_le_mul_right ha hn, (Nat.le_add_left _ _).trans hw⟩
  have hm {s : X} (hs : s ∈ S) : 8 * (ok s)ᶜ.card ≤ n := (Nat.le_add_right _ _).trans (good hs).1
  refine ⟨S, card_light w (Nat.pow_pos hn) hsum, ?_,
    fun s hs => (Nat.le_add_left _ _).trans (good hs).1, fun s hs => (good hs).2⟩
  intro s hs t ht hne
  have hi : (ok s ∩ ok t).card ≤ dh (p s) (p t) := by
    apply card_le_card
    intro i hi
    obtain ⟨his, hit⟩ := mem_inter.mp hi
    exact mem_filter.mpr ⟨mem_univ _, fun he => hne (hv s t i his hit he)⟩
  have hcover := card_add_card_compl (ok s ∩ ok t)
  rw [compl_inter] at hcover
  have hu := card_union_le (ok s)ᶜ (ok t)ᶜ
  have hs' := hm hs
  have ht' := hm ht
  omega

end Erdos713.Latin
