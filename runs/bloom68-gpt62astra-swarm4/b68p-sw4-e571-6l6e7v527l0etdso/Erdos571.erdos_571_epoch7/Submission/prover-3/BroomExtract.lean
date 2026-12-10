import Submission.BroomGrow

/-! # Extraction of a broom from rich pairs -/

namespace E571

open BroomCount BroomGrow

/-- If every endpoint in a sufficiently large set `Y` is rich from `x`, we can
extract a broom of any prescribed smaller arm length, avoiding `Z`. -/
theorem rich_broom (j i s t C W : ℕ) (hj : 2 ≤ j) (hi : i < j) :
    ∃ M : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (D : ℕ) (x : V) (Y Z : Finset V),
      1 ≤ D → (∀ v, G.degree v ≤ D) → D^(j-1) ≤ C * Y.card → Z.card ≤ W → x ∉ Z →
      (∀ y ∈ Y, RichPair G j M x y) → Nonempty (Broom G s t i Y Z) := by
  let K := demand s t i
  refine ⟨(K + j*W + 1) * C, ?_⟩
  intro V _ G _ D x Y Z hD deg hY hZ hx rich
  have hpos : 0 < D^(j-1) := pow_pos (by omega) _
  have lower : (K + j*W + 1) * D^(j-1) ≤ ((K + j*W + 1) * C) * Y.card := calc
    _ ≤ (K + j*W + 1) * (C * Y.card) := Nat.mul_le_mul_left _ hY
    _ = _ := (Nat.mul_assoc ..).symm
  have hblocked : (blocked G j x Z).card ≤ j * W * D^(j-1) :=
    (card_blocked_le deg j x Z).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hZ))
  have hgood : K * D^(j-1) < (good G j x Y Z).card := by
    have h := lower.trans (rich_card_le hj hx rich)
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at h
    omega
  cases j with
  | zero => omega
  | succ n =>
    obtain ⟨r, hr⟩ := dense_tail (K := K) (n := n) (i := i) deg (by omega) x Y Z
      (by simpa using hgood)
    exact broom_of_dense deg hr

end E571
