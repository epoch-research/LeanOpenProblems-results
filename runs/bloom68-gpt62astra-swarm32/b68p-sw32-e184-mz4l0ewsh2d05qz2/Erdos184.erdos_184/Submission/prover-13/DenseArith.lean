import Submission.DenseSetup

/-! Parameter inequalities for the robust cluster oracle. -/

namespace Erdos184Aux
variable {n q : ℕ}

theorem DenseScale.ge_fivehundred (hs : DenseScale n q) : 500 ≤ q :=
  le_trans (by norm_num1) hs.1

theorem DenseScale.reservoir_small (hs : DenseScale n q) : 132 * q^99 ≤ n := by
  calc
    132 * q^99 ≤ q * q^99 := Nat.mul_le_mul_right _ ((by decide : 132 ≤ 500).trans hs.ge_fivehundred)
    _ = q^100 := (pow_succ' q 99).symm
    _ ≤ n := hs.2.1

/-- Choose `q^26+1` layer steps, guaranteeing almost the entire cluster is reached. -/
theorem DenseScale.layer_iterations (hs : DenseScale n q) :
    n < (q ^ 26 + 1) * q^75 ∧ (q^26+1)+2 ≤ q^27 := by
  have : 0 < q := by have h := hs.ge_fivehundred; omega
  constructor
  · calc
      _ ≤ q^101 := hs.2.2
      _ = q^26*q^75 := (pow_add q 26 75)
      _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos this _)
  · have hq : 3 ≤ q := by have h := hs.ge_fivehundred; omega
    have h3 : 3 ≤ q^26 := by calc
      3 ≤ q^1 := by simpa
      _ ≤ _ := Nat.pow_le_pow_right this (by decide)
    calc
      q^26+1+2 ≤ q^26 * 2 := by omega
      _ ≤ q^26 * q := Nat.mul_le_mul_left _ (by omega)
      _ = q^27 := (pow_succ _ _).symm

/-- Dense-routing endpoint/block predecessor quota surviving forbidden sets. -/
theorem DenseScale.forbidden_card_budget (hs : DenseScale n q) {w f : ℕ}
    (hw : w ≤ q^69) (hf : f ≤ q^135) :
    w + 2*f / q^67 + q^67 < q^70 := by
  have hq := hs.ge_fivehundred
  have hq0 : 0 < q := by omega
  have hpos : 0 < q^67 := pow_pos hq0 _
  have hspl : q^135 = q^68*q^67 := pow_add q 68 67
  have hmul : 2*f / q^67 ≤ 2*q^68 := by
    calc
      2*f / q^67 ≤ 2*q^135/q^67 := Nat.div_le_div_right (Nat.mul_le_mul_left _ hf)
      _ = 2*q^68 := by rw [hspl, ← Nat.mul_assoc, Nat.mul_div_cancel _ hpos]
  have h6769 : q^67 ≤ q^69 := Nat.pow_le_pow_right hq0 (by decide)
  have h6869 : q^68 ≤ q^69 := Nat.pow_le_pow_right hq0 (by decide)
  calc
    _ ≤ q^69 * 4 := by omega
    _ < q^69 * q := Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hq0 _)
    _ = q^70 := (pow_succ _ _).symm

end Erdos184Aux
