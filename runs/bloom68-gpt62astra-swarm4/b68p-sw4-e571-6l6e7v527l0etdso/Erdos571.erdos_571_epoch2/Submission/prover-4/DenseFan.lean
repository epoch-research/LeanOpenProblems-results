import Mathlib

/-! An elementary finite dependent-random-choice bound. The common neighborhood
retains a constant fraction of all columns independently of their number. This
is the unbalanced form useful for rectangles in the anchored lift. -/

namespace Erdos571.Anchor

open Finset

/-- From a bipartite relation of density at least `1/c` between `X` (rows)
and `Y` (columns), extract `h` distinct rows with a positive fraction of all
columns as common neighbors. `f y` is the set of rows in column `y`.
All constants are explicit, and no balance condition on `|X|, |Y|` is needed. -/
theorem denseFan {α β : Type*} (X : Finset α) (Y : Finset β) (f : β → Finset α)
    (c h : ℕ) (hc : 0 < c) (hx : 4*c*(h+1) ≤ X.card)
    (hf : ∀ y ∈ Y, f y ⊆ X)
    (hd : X.card * Y.card ≤ c * ∑ y ∈ Y, (f y).card) :
    ∃ U ⊆ X, U.card = h ∧ ∃ W ⊆ Y,
      Y.card ≤ 2*c*(4*c)^h * W.card ∧ ∀ y ∈ W, U ⊆ f y := by
  classical
  let B := Y.filter (fun y ↦ X.card ≤ 2*c*(f y).card)
  have hB : B ⊆ Y := filter_subset _ _
  have hX : 0 < X.card := (show 0 < 4*c*(h+1) by positivity).trans_le hx
  have hBp : Y.card ≤ 2*c*B.card := by
    have point (y) (hy : y ∈ Y) : 2*c*(f y).card ≤
        X.card + (if y ∈ B then 2*c*X.card else 0) := by
      by_cases hyB : y ∈ B
      · simp only [if_pos hyB]
        exact (Nat.mul_le_mul_left _ (card_le_card (hf y hy))).trans (Nat.le_add_left ..)
      · have hlt : 2*c*(f y).card < X.card := by
          by_contra! h
          exact hyB (mem_filter.mpr ⟨hy,h⟩)
        simp [hyB]; omega
    have hs := sum_le_sum point
    have hs' : (∑ y ∈ Y, if y ∈ B then 2*c*X.card else 0) = B.card*(2*c*X.card) := by
      rw [sum_ite_mem]; simp [inter_eq_right.mpr hB]
    rw [← mul_sum, sum_add_distrib, hs'] at hs
    simp only [sum_const, smul_eq_mul] at hs
    apply Nat.le_of_mul_le_mul_left _ hX
    nlinarith
  have grow (j : ℕ) : j ≤ h → ∃ U ⊆ X, U.card = j ∧ ∃ W ⊆ B,
      B.card ≤ (4*c)^j * W.card ∧ ∀ y ∈ W, U ⊆ f y := by
    induction j with
    | zero => exact fun _ ↦ ⟨∅, by simp, by simp, B, by simp, by simp, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨U,hUX,hu,W,hWB,hw,huw⟩ := ih (by omega)
      let A := X \ U
      have ha : A.card+U.card = X.card := card_sdiff_add_card_eq_card hUX
      have hu' : h+1 ≤ X.card := (Nat.le_mul_of_pos_left _ (show 0 < 4*c by positivity)).trans hx
      have hA : A.Nonempty := card_pos.mp (by omega)
      have point (y) (hy : y ∈ W) : X.card ≤
          4*c*(A.filter (fun x ↦ x ∈ f y)).card := by
        have hyG : y ∈ B := hWB hy
        have bound : X.card ≤ 2*c*(f y).card := (mem_filter.mp hyG).2
        have sub := hf y (hB hyG)
        have hfilt : A.filter (fun x ↦ x ∈ f y) = f y \ U := by
          ext x
          constructor
          · intro h; have ht := mem_filter.mp h
            exact mem_sdiff.mpr ⟨ht.2,(mem_sdiff.mp ht.1).2⟩
          · intro h; have ht := mem_sdiff.mp h
            exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨sub ht.1,ht.2⟩,ht.1⟩
        rw [hfilt]
        have t := Nat.mul_le_mul_left (2*c) (card_le_card_sdiff_add_card (s := f y) (t := U))
        have cU : 4*c*U.card ≤ X.card := (Nat.mul_le_mul_left _ (by omega : U.card ≤ h+1)).trans hx
        nlinarith
      have inc : (∑ y ∈ W, (A.filter (fun x ↦ x ∈ f y)).card) =
          ∑ x ∈ A, (W.filter (fun y ↦ x ∈ f y)).card := by
        simp_rw [card_filter]; rw [sum_comm]
      have bound := sum_le_sum point
      rw [← mul_sum, inc, mul_sum] at bound
      simp only [sum_const, smul_eq_mul] at bound
      have av : (∑ _ ∈ A, W.card) ≤ ∑ x ∈ A, 4*c*(W.filter (fun y ↦ x ∈ f y)).card := by
        calc
          _ = A.card*W.card := by simp
          _ ≤ W.card*X.card := (Nat.mul_le_mul_right W.card (show A.card ≤ X.card by omega)).trans_eq (Nat.mul_comm X.card W.card)
          _ ≤ _ := bound
      obtain ⟨x,hxA,good⟩ := exists_le_of_sum_le hA av
      have hxX : x ∈ X := (mem_sdiff.mp hxA).1
      have hxU : x ∉ U := (mem_sdiff.mp hxA).2
      let W' := W.filter (fun y ↦ x ∈ f y)
      refine ⟨insert x U, insert_subset hxX hUX, by simp [hxU,hu], W',
        (filter_subset _ _).trans hWB, ?_, ?_⟩
      · calc
          _ ≤ (4*c)^j * W.card := hw
          _ ≤ (4*c)^j * (4*c*W'.card) := Nat.mul_le_mul_left _ good
          _ = _ := by simp only [pow_succ, mul_assoc]
      · intro y hy
        exact insert_subset (mem_filter.mp hy).2 (huw y (mem_filter.mp hy).1)
  obtain ⟨U,hU,hu,W,hW,hw,huw⟩ := grow h le_rfl
  exact ⟨U,hU,hu,W,hW.trans hB, hBp.trans (by simpa only [mul_assoc] using Nat.mul_le_mul_left (2*c) hw), huw⟩

end Erdos571.Anchor
