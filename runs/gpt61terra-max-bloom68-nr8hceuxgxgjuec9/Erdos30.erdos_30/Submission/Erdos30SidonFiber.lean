import Submission.Erdos30Upper
import Mathlib.Algebra.Order.Chebyshev

/-!
# The shared-difference obstruction for colored Sidon rulers

All positive differences between points of the same color are distinct,
including across colors.  This yields a global square bound which is the
combinatorial input to the composite-ring obstruction.  No all-size Sidon
construction or Erdős 30 estimate is asserted here.
-/

namespace Erdos30SidonFiber

/-- Ordered distinct pairs with equal colors. -/
noncomputable def sameColorPairs {κ : Type*} [DecidableEq κ]
    (A : Finset ℕ) (color : ℕ → κ) : Finset (ℕ × ℕ) :=
  A.offDiag.filter (fun z => color z.1 = color z.2)

/-- The pairs of equal color with strictly positive first-minus-second difference. -/
noncomputable def positiveColorPairs {κ : Type*} [DecidableEq κ]
    (A : Finset ℕ) (color : ℕ → κ) : Finset (ℕ × ℕ) :=
  (sameColorPairs A color).filter (fun z => z.2 < z.1)

/-- Positive same-color differences are globally unique in a Sidon set. -/
theorem positive_color_pairs_le {κ : Type*} [DecidableEq κ]
    (A : Finset ℕ) (hs : IsSidon (A : Set ℕ)) (color : ℕ → κ) (D : Finset ℕ)
    (hallowed : ∀ x ∈ A, ∀ y ∈ A, y < x → color x = color y → x - y ∈ D) :
    (positiveColorPairs A color).card ≤ D.card := by
  classical
  apply Finset.card_le_card_of_injOn (fun z : ℕ × ℕ => z.1 - z.2)
  · rintro ⟨x, y⟩ hz
    simp only [Finset.mem_coe, positiveColorPairs, sameColorPairs,
      Finset.mem_filter, Finset.mem_offDiag] at hz
    exact hallowed x hz.1.1.1 y hz.1.1.2.1 hz.2 hz.1.2
  · rintro ⟨x, y⟩ hx ⟨z, w⟩ hz heq
    simp only [Finset.mem_coe, positiveColorPairs, sameColorPairs,
      Finset.mem_filter, Finset.mem_offDiag] at hx hz
    dsimp only at heq
    have hadd : x + w = z + y := by omega
    have hh := Erdos30Upper.sidon_difference_unique hs hx.1.1.1 hx.1.1.2.1
      hz.1.1.1 hz.1.1.2.1 (by omega) hadd
    exact Prod.ext hh.1 hh.2

/-- Swapping the entries identifies the positive and negative equal-color pairs. -/
lemma sameColorPairs_card (κ : Type*) [DecidableEq κ]
    (A : Finset ℕ) (color : ℕ → κ) :
    (sameColorPairs A color).card = 2 * (positiveColorPairs A color).card := by
  classical
  let P := sameColorPairs A color
  let Q := positiveColorPairs A color
  let Q' := P.filter (fun z => ¬ z.2 < z.1)
  have hsplit : P.card = Q.card + Q'.card := by
    simpa only [P, Q, Q', positiveColorPairs] using
      (Finset.card_filter_add_card_filter_not
        (s := sameColorPairs A color) (fun z => z.2 < z.1)).symm
  have hswap : Q.card = Q'.card := by
    apply Finset.card_equiv (Equiv.prodComm ℕ ℕ)
    rintro ⟨x, y⟩
    simp only [Q, Q', P, positiveColorPairs, sameColorPairs, Finset.mem_filter,
      Finset.mem_offDiag, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    constructor
    · rintro ⟨⟨⟨hx, hy, hne⟩, heq⟩, hlt⟩
      exact ⟨⟨⟨hy, hx, Ne.symm hne⟩, heq.symm⟩, by omega⟩
    · rintro ⟨⟨⟨hy, hx, hne⟩, heq⟩, hnot⟩
      exact ⟨⟨⟨hx, hy, Ne.symm hne⟩, heq.symm⟩, by omega⟩
  dsimp only [P, Q] at *
  omega

/-- The color fiber of an integer set. -/
noncomputable def colorFiber {κ : Type*} [DecidableEq κ]
    (A : Finset ℕ) (color : ℕ → κ) (c : κ) : Finset ℕ :=
  A.filter (fun x => color x = c)

lemma sameColorPairs_fiber {κ : Type*} [DecidableEq κ]
    (A : Finset ℕ) (color : ℕ → κ) (c : κ) :
    (sameColorPairs A color).filter (fun z => color z.1 = c) =
      (colorFiber A color c).offDiag := by
  classical
  ext ⟨x, y⟩
  simp only [sameColorPairs, colorFiber, Finset.mem_filter, Finset.mem_offDiag]
  constructor
  · rintro ⟨⟨⟨hx, hy, hne⟩, hxy⟩, hxc⟩
    exact ⟨⟨hx, hxc⟩, ⟨hy, hxy.symm.trans hxc⟩, hne⟩
  · rintro ⟨⟨hx, hxc⟩, ⟨hy, hyc⟩, hne⟩
    exact ⟨⟨⟨hx, hy, hne⟩, hxc.trans hyc.symm⟩, hxc⟩

/-- Count all ordered within-color pairs by the colors. -/
lemma sameColorPairs_card_fiberwise {κ : Type*} [DecidableEq κ]
    (A : Finset ℕ) (color : ℕ → κ) (C : Finset κ)
    (hcolor : ∀ x ∈ A, color x ∈ C) :
    (sameColorPairs A color).card =
      ∑ c ∈ C, (colorFiber A color c).card * ((colorFiber A color c).card - 1) := by
  classical
  calc
    (sameColorPairs A color).card =
        ∑ c ∈ C, ((sameColorPairs A color).filter (fun z => color z.1 = c)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro z hz
      simp only [Finset.mem_coe, sameColorPairs, Finset.mem_filter,
        Finset.mem_offDiag] at hz
      exact hcolor z.1 hz.1.1
    _ = ∑ c ∈ C, (colorFiber A color c).card * ((colorFiber A color c).card - 1) := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [sameColorPairs_fiber, Finset.offDiag_card, Nat.mul_sub, Nat.mul_one]

/-- Cauchy--Schwarz, with the within-color pair count displayed explicitly.
    This inequality does not itself require the Sidon property. -/
theorem color_pair_square_bound {κ : Type*} [DecidableEq κ]
    (A : Finset ℕ) (color : ℕ → κ) (C : Finset κ)
    (hcolor : ∀ x ∈ A, color x ∈ C) :
    A.card ^ 2 ≤ C.card * (A.card + (sameColorPairs A color).card) := by
  classical
  let n := fun c => (colorFiber A color c).card
  have hsum : A.card = ∑ c ∈ C, n c := by
    apply Finset.card_eq_sum_card_fiberwise
    exact hcolor
  have hpairs : (sameColorPairs A color).card = ∑ c ∈ C, n c * (n c - 1) :=
    sameColorPairs_card_fiberwise A color C hcolor
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) C n (fun _ => 1)
  have hcs' : (∑ c ∈ C, n c) ^ 2 ≤ C.card * ∑ c ∈ C, (n c) ^ 2 := by
    simpa [mul_comm] using hcs
  have hsq : (∑ c ∈ C, (n c) ^ 2) =
      (∑ c ∈ C, n c) + ∑ c ∈ C, n c * (n c - 1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c hc
    cases n c with
    | zero => simp
    | succ k => simp only [Nat.succ_sub_one]; ring
  rw [hsq, ← hsum, ← hpairs] at hcs'
  exact hcs'

/-- A common difference pool of size `|D|`, shared across all color classes,
    imposes the sharp quadratic color-fiber counting inequality. -/
theorem sidon_color_difference_bound {κ : Type*} [DecidableEq κ]
    (A : Finset ℕ) (hs : IsSidon (A : Set ℕ)) (color : ℕ → κ)
    (C : Finset κ) (hcolor : ∀ x ∈ A, color x ∈ C) (D : Finset ℕ)
    (hallowed : ∀ x ∈ A, ∀ y ∈ A, y < x → color x = color y → x - y ∈ D) :
    A.card ^ 2 ≤ C.card * (A.card + 2 * D.card) := by
  have hpairs : (sameColorPairs A color).card ≤ 2 * D.card := by
    rw [sameColorPairs_card κ A color]
    exact Nat.mul_le_mul_left 2 (positive_color_pairs_le A hs color D hallowed)
  have h := color_pair_square_bound A color C hcolor
  exact h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hpairs _))

#print axioms sidon_color_difference_bound

end Erdos30SidonFiber
