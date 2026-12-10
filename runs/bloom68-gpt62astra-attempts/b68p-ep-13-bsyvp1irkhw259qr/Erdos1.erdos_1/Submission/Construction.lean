import Submission.CodeDefs

/-! # A one-bit switch and its recursive enlargement -/

namespace Erdos1Switch

private theorem root_cases (R : Finset Unit) : R = ∅ ∨ R = {()} := by
  by_cases h : () ∈ R
  · right
    ext ⟨⟩
    simp [h]
  · left
    ext ⟨⟩
    simp [h]

/-- The one-bit switch, whose two states have checksums zero and one. -/
def seed : Code Unit where
  q := 1
  w := fun _ => 1
  odd := odd_one
  small := by simp
  move S := by
    rcases root_cases S with rfl | rfl
    · exact ⟨{()}, Or.inl (by simp [value])⟩
    · exact ⟨∅, Or.inr (by simp [value])⟩

theorem seed_q : seed.q = 1 := rfl

/-- Adjoin a root and two scaled copies of the old switch. -/
noncomputable def grow {ι : Type} [Fintype ι] (c : Code ι) : Code (Unit ⊕ (ι ⊕ ι)) := by
  let B := 2 ^ Fintype.card ι
  let Q := c.q * (2 * B - c.q)
  let sx := 2 * (B - c.q)
  let sy := 2 * B
  let W : Unit ⊕ (ι ⊕ ι) → ℕ := Sum.elim (fun _ => Q)
    (Sum.elim (fun i => sx * c.w i) (fun i => sy * c.w i))
  have hq : c.q < B := c.small
  have hsize : 2 ^ Fintype.card (Unit ⊕ (ι ⊕ ι)) = sy * B := by
    simp only [Fintype.card_sum, Fintype.card_unit, pow_add, pow_one, sy, B, mul_assoc]
  refine { q := Q, w := W, odd := ?_, small := ?_, move := ?_ }
  · apply c.odd.mul
    exact (Nat.odd_sub' (show c.q ≤ 2 * B by omega)).2 (iff_of_true c.odd (even_two_mul B))
  · rw [hsize]
    calc
      Q ≤ c.q * sy := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ < B * sy := Nat.mul_lt_mul_of_pos_right hq (by dsimp only [sy]; omega)
      _ = sy * B := Nat.mul_comm ..
  · intro S
    obtain ⟨R, X, Y, rfl⟩ : ∃ (R : Finset Unit) (X Y : Finset ι),
        S = R.disjSum (X.disjSum Y) :=
      ⟨S.toLeft, S.toRight.toLeft, S.toRight.toRight,
        by simp only [Finset.toLeft_disjSum_toRight]⟩
    have hV (r : Finset Unit) (x y : Finset ι) :
        value W (r.disjSum (x.disjSum y)) =
          r.card * Q + (sx * value c.w x + sy * value c.w y) := by
      simp [value, W, Finset.mul_sum]
    rcases root_cases R with rfl | rfl
    · -- Root off: switch it on without changing either block.
      refine ⟨({()} : Finset Unit).disjSum (X.disjSum Y), Or.inl ⟨?_, ?_⟩⟩
      · simp only [hV, Finset.card_singleton, Finset.card_empty, one_mul, zero_mul, zero_add]
        exact Nat.add_comm ..
      · simp only [Finset.card_disjSum, Finset.card_singleton, Finset.card_empty, zero_add]
        omega
    · -- Root on: switch it off. The two ordinary block gains pay for two root weights.
      have hgain : sx * c.q + sy * c.q = Q + Q := by
        dsimp only [sx, sy, Q]
        rw [show 2 * B - c.q = B + (B - c.q) by omega]
        ring
      obtain ⟨X', ⟨hx, hxCard⟩ | hx⟩ := c.move X
      · obtain ⟨Y', ⟨hy, hyCard⟩ | hy⟩ := c.move Y
        · refine ⟨(∅ : Finset Unit).disjSum (X'.disjSum Y'), Or.inl ⟨?_, ?_⟩⟩
          · simp only [hV, Finset.card_empty, Finset.card_singleton, zero_mul, one_mul, zero_add]
            linear_combination sx * hx + sy * hy + hgain
          · simp only [Finset.card_disjSum, Finset.card_empty, Finset.card_singleton, zero_add,
              hxCard, hyCard]
            omega
        · -- A wrap in Y costs sy * B, exactly the new cube size.
          refine ⟨(∅ : Finset Unit).disjSum (X'.disjSum Y'), Or.inr ?_⟩
          change value c.w Y' + B = value c.w Y + c.q at hy
          simp only [hV, Finset.card_empty, Finset.card_singleton, zero_mul, one_mul, zero_add,
            hsize]
          linear_combination sx * hx + sy * hy + hgain
      · -- A wrap in X skips Y: the X wrap plus the forgone Y gain costs the new cube size.
        refine ⟨(∅ : Finset Unit).disjSum (X'.disjSum Y), Or.inr ?_⟩
        change value c.w X' + B = value c.w X + c.q at hx
        have hwrap : sy * B = sx * B + sy * c.q := by
          dsimp only [sx, sy]
          linear_combination (2 * B) * (Nat.sub_add_cancel hq.le).symm
        simp only [hV, Finset.card_empty, Finset.card_singleton, zero_mul, one_mul, zero_add,
          hsize]
        linear_combination sx * hx + hgain + hwrap

theorem grow_q {ι : Type} [Fintype ι] (c : Code ι) :
    (grow c).q = c.q * (2 * (2 ^ Fintype.card ι) - c.q) := rfl

end Erdos1Switch
