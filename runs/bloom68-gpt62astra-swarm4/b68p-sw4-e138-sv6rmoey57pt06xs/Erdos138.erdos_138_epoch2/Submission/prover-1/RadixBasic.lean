import Submission.CarryPatterns

/-!
# Radix digits and carries along an arithmetic progression

The quotient at a digit boundary splits into the two original quotients and
one carry from below. Taking the difference of this decomposition at adjacent
boundaries gives the effect on a single digit.
-/

namespace Erdos138.Radix

open Finset

/-- The `i`-th digit, starting with `i = 0` for the units digit. -/
def digit (b i n : ℕ) : ℕ := n / b ^ i % b

/-- The first `m` base-`b` digits evaluated at the weight `Q`. -/
def signature (b Q m n : ℕ) : ℕ := ∑ i ∈ range m, Q ^ i * digit b i n

/-- The sum of the squares of the first `m` digits. -/
def energy (b m n : ℕ) : ℕ := ∑ i ∈ range m, (digit b i n) ^ 2

/-- The carry into position `j` when forming `a + t * d`. -/
def carry (b a d j : ℕ) (t : ℕ) : ℕ := ((a % b ^ j) + t * (d % b ^ j)) / b ^ j

theorem digit_lt {b i n : ℕ} (hb : 0 < b) : digit b i n < b := Nat.mod_lt _ hb

@[simp] theorem carry_zero (b a d t : ℕ) : carry b a d 0 t = 0 := by
  simp [carry, Nat.mod_one]

theorem carry_eq_zero_of_lt {b a d m t : ℕ} (ht : a + t * d < b ^ m) :
    carry b a d m t = 0 := by
  apply Nat.div_eq_of_lt
  exact lt_of_le_of_lt (Nat.add_le_add (Nat.mod_le a _) (Nat.mul_le_mul_left t (Nat.mod_le d _))) ht

theorem carry_le {b a d j t : ℕ} (hb : 0 < b) : carry b a d j t ≤ t := by
  have hM : 0 < b ^ j := pow_pos hb j
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hM).2
  rw [Nat.succ_mul, Nat.add_comm (t * b ^ j)]
  exact Nat.add_lt_add_of_lt_of_le (Nat.mod_lt a hM) (Nat.mul_le_mul_left t (Nat.mod_lt d hM).le)

private theorem quotient_add_step {b a d j t : ℕ} (hb : 0 < b) :
    (a + t * d) / b ^ j = a / b ^ j + t * (d / b ^ j) + carry b a d j t := by
  have hsplit : a + t * d = b ^ j * (a / b ^ j + t * (d / b ^ j)) +
      (a % b ^ j + t * (d % b ^ j)) := by
    calc
      a + t * d = (b ^ j * (a / b ^ j) + a % b ^ j) +
          t * (b ^ j * (d / b ^ j) + d % b ^ j) := by rw [Nat.div_add_mod, Nat.div_add_mod]
      _ = _ := by ring
  rw [hsplit, Nat.mul_add_div (pow_pos hb j)]
  rfl

private theorem digit_eq_sub (b j n : ℕ) :
    (digit b j n : ℤ) = ((n / b ^ j : ℕ) : ℤ) - (b : ℤ) * ((n / b ^ (j + 1) : ℕ) : ℤ) := by
  have h : digit b j n + b * (n / b ^ (j + 1)) = n / b ^ j := by
    simpa only [digit, Nat.div_div_eq_div_mul, pow_succ] using Nat.mod_add_div (n / b ^ j) b
  apply eq_sub_of_add_eq
  exact_mod_cast h

/-- The incoming carry is added to a digit, and the outgoing carry costs `b` per unit. -/
theorem digit_add_step {b a d j t : ℕ} (hb : 0 < b) :
    (digit b j (a + t * d) : ℤ) = (digit b j a : ℤ) + (t : ℤ) * (digit b j d : ℤ) +
      (carry b a d j t : ℤ) - (b : ℤ) * (carry b a d (j + 1) t : ℤ) := by
  simp only [digit_eq_sub, quotient_add_step (a := a) (t := t) (d := d) hb, Nat.cast_add,
    Nat.cast_mul]
  ring

private theorem signature_succ (b Q m n : ℕ) :
    signature b Q (m + 1) n = signature b Q m n + Q ^ m * digit b m n :=
  sum_range_succ _ _

/-- Before imposing the size bound on `a + t * d`, keep the top carry as a boundary term. -/
private theorem signature_add_with_tail {b Q m a d t : ℕ} (hb : 0 < b) :
    (signature b Q m (a + t * d) : ℤ) = (signature b Q m a : ℤ) + (t : ℤ) * (signature b Q m d : ℤ) +
      ((Q : ℤ) - b) * (∑ j ∈ range m, (Q : ℤ) ^ j * (carry b a d (j + 1) t : ℤ)) -
      (Q : ℤ) ^ m * (carry b a d m t : ℤ) := by
  induction m with
  | zero => simp [signature]
  | succ m ih =>
    simp only [signature_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, sum_range_succ, pow_succ]
    rw [ih, digit_add_step hb]
    ring

/-- Weighted digit addition when the progression term fits in `m` digits. -/
theorem signature_add_step {b Q m a d t : ℕ} (hb : 0 < b) (ht : a + t * d < b ^ m) :
    (signature b Q m (a + t * d) : ℤ) = (signature b Q m a : ℤ) + (t : ℤ) * (signature b Q m d : ℤ) +
      ((Q : ℤ) - b) * ∑ j ∈ range m, (Q : ℤ) ^ j * (carry b a d (j + 1) t : ℤ) := by
  simpa only [carry_eq_zero_of_lt ht, Nat.cast_zero, mul_zero, sub_zero] using
    (signature_add_with_tail (Q := Q) (m := m) (a := a) (d := d) (t := t) hb)

theorem signature_le {b Q m n : ℕ} (hb : 0 < b) (hQ : 1 ≤ Q) :
    signature b Q m n ≤ m * b * Q ^ m := by
  calc
    signature b Q m n ≤ ∑ _i ∈ range m, Q ^ m * b := by
      apply sum_le_sum
      intro i hi
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hQ (mem_range.mp hi).le) (digit_lt hb).le
    _ = m * b * Q ^ m := by simp [mul_assoc, mul_comm, mul_left_comm]

/-- Distinct numbers below `b ^ m` differ at one of the first `m` digits. -/
theorem digit_separates {b m x y : ℕ} (hb : 1 < b) (hx : x < b ^ m) (hy : y < b ^ m)
    (hne : x ≠ y) : ∃ i : Fin m, digit b i x ≠ digit b i y := by
  induction m generalizing x y with
  | zero => simp only [pow_zero] at hx hy; omega
  | succ m ih =>
    by_cases hlow : x % b = y % b
    · have hne' : x / b ≠ y / b := by
        intro hq
        apply hne
        calc
          x = b * (x / b) + x % b := (Nat.div_add_mod x b).symm
          _ = b * (y / b) + y % b := by rw [hq, hlow]
          _ = y := Nat.div_add_mod y b
      have hb' : 0 < b := lt_trans Nat.zero_lt_one hb
      obtain ⟨i, hi⟩ := ih ((Nat.div_lt_iff_lt_mul hb').2 (by simpa [pow_succ] using hx))
        ((Nat.div_lt_iff_lt_mul hb').2 (by simpa [pow_succ] using hy)) hne'
      exact ⟨i.succ, by simpa only [digit, Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul] using hi⟩
    · exact ⟨0, by simpa [digit] using hlow⟩

end Erdos138.Radix
