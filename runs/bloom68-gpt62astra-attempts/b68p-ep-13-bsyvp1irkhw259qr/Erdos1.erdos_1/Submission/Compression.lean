import Submission.Construction

/-!
# Decay of the normalized modulus

Write `B = 2 ^ n` for the size of the switch's state space. In the enlarged switch,
`B' = 2 B²` while `q' = q (2 B - q)`. Thus the ratio `q / B` decreases by half its
square. If this ratio had a uniform positive lower bound, each enlargement would
decrease it by at least a fixed positive amount.
-/
namespace Erdos1Switch

noncomputable def rate {ι : Type} [Fintype ι] (c : Code ι) : ℝ :=
  c.q / (2 : ℝ) ^ Fintype.card ι

private theorem rate_grow {ι : Type} [Fintype ι] (c : Code ι) :
    rate (grow c) = rate c - (rate c) ^ 2 / 2 := by
  have h : c.q ≤ 2 * 2 ^ Fintype.card ι := by have := c.small; omega
  rw [rate, grow_q, Nat.cast_mul, Nat.cast_sub h]
  simp only [rate, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Fintype.card_sum,
    Fintype.card_unit, pow_add, pow_one]
  field_simp

/-- No positive number bounds the normalized moduli of all switches from below. -/
theorem no_positive_rate (δ : ℝ) (hδ : 0 < δ)
    (H : ∀ (ι : Type) [Fintype ι] (c : Code ι), δ ≤ rate c) : False := by
  have iter (k : ℕ) : ∀ (ι : Type) [Fintype ι] (c : Code ι),
      δ + (k : ℝ) * (δ ^ 2 / 2) ≤ rate c := by
    induction k with
    | zero => simpa using H
    | succ k ih =>
      intro ι inst c
      have h := ih _ (grow c)
      rw [rate_grow] at h
      have hs := pow_le_pow_left₀ hδ.le (H ι c) 2
      push_cast
      linarith
  have hd : 0 < δ ^ 2 / 2 := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (rate seed / (δ ^ 2 / 2))
  have hlt := (div_lt_iff₀ hd).mp hk
  linarith [iter k Unit seed]

end Erdos1Switch
