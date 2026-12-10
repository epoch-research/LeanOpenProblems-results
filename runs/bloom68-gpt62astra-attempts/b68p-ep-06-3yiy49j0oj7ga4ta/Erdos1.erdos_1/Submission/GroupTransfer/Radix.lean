import Mathlib

/-!
# Integer mixed radix with signed differences

`place b j` is the product of the bases strictly below slot `j`. No carry
is possible in a *zero* with signed digits strictly shorter than their base.
The unrestricted top digit is important: it will detect equality of counts.
-/

namespace Erdos1.GroupTransfer

open Finset

/-- Little-endian place weights; the empty prefix has product one. -/
def place : {k : ℕ} → (Fin k → ℕ) → Fin k → ℕ
  | 0, _, j => Fin.elim0 j
  | k + 1, b, j => Fin.cases 1 (fun u => b 0 * place (fun t : Fin k => b t.succ) u) j

@[simp] theorem place_zero {k : ℕ} (b : Fin (k+1) → ℕ) : place b 0 = 1 := rfl
@[simp] theorem place_succ {k : ℕ} (b : Fin (k+1) → ℕ) (j : Fin k) :
    place b j.succ = b 0 * place (fun t : Fin k => b t.succ) j := rfl

theorem place_pos {k : ℕ} (b : Fin k → ℕ) (hb : ∀ j, 0 < b j) (j : Fin k) :
    0 < place b j := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    refine Fin.cases (by simp) (fun t => ?_) j
    exact Nat.mul_pos (hb 0) (ih _ (fun u => hb u.succ) t)

/-- A nonnegative mixed-radix word with every digit in range is below the top place. -/
theorem word_lt {k : ℕ} (b d : Fin k → ℕ) (hd : ∀ j, d j < b j) :
    ∑ j, place b j * d j < ∏ j, b j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    simp only [place_zero, one_mul, place_succ, mul_assoc, ← mul_sum]
    have ht := ih (fun j => b j.succ) (fun j => d j.succ) (fun j => hd j.succ)
    calc
      _ < b 0 + b 0 * ∑ j : Fin k, place (fun t => b t.succ) j * d j.succ :=
        Nat.add_lt_add_right (hd 0) _
      _ = b 0 * ((∑ j : Fin k, place (fun t => b t.succ) j * d j.succ) + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ht

/-- Signed zero decoding by exact division, not by a separation estimate on
all possible signed words (the latter would be false). -/
theorem noCarry {k : ℕ} (b : Fin k → ℕ) (d : Fin k → ℤ) (c : ℤ)
    (hd : ∀ j, |d j| < (b j : ℤ))
    (hz : (↑(∏ j, b j) : ℤ) * c + ∑ j, (place b j : ℤ) * d j = 0) :
    c = 0 ∧ ∀ j, d j = 0 := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    let t := (↑(∏ j : Fin k, b j.succ) : ℤ) * c +
      ∑ j : Fin k, (place (fun i => b i.succ) j : ℤ) * d j.succ
    have he : (b 0 : ℤ) * t + d 0 = 0 := by
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ] at hz
      simp only [place_succ, place_zero, Nat.cast_one, one_mul, Nat.cast_mul, mul_assoc,
        ← mul_sum] at hz
      dsimp [t]
      linear_combination hz
    have h0 : d 0 = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-t, by linarith⟩ (hd 0)
    have hpos : (0 : ℤ) < b 0 := (abs_nonneg _).trans_lt (hd 0)
    rw [h0, add_zero] at he
    have ht := ih (fun i => b i.succ) (fun i => d i.succ) (fun i => hd i.succ)
      ((mul_eq_zero.mp he).resolve_left hpos.ne')
    exact ⟨ht.1, Fin.cases h0 ht.2⟩

@[simp] theorem place_const {k : ℕ} (b : ℕ) (j : Fin k) : place (fun _ => b) j = b ^ j.val := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih => exact Fin.cases (by simp) (fun i => by simp [ih, pow_succ']) j

/-- A signed binary zero with coefficients in `{-1,0,1}` is trivial. -/
theorem binary_zero {r : ℕ} (f : Fin r → ℤ) (hf : ∀ l, |f l| ≤ 1)
    (hz : ∑ l, f l * (2 : ℤ)^l.val = 0) : ∀ l, f l = 0 := by
  apply (noCarry (fun _ => 2) f 0 (fun l => by have := hf l; omega) ?_).2
  simpa [mul_comm] using hz

/-- Triangle bound on a ternary difference of nonnegative weighted sums. -/
theorem ternary_bound {X : Type*} [Fintype X] (w : X → ℕ) (e : X → ℤ) (he : ∀ i, |e i| ≤ 1) :
    |∑ i, e i * (w i : ℤ)| ≤ (↑(∑ i, w i) : ℤ) := by
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (w i))]
  simpa using mul_le_mul_of_nonneg_right (he i) (Nat.cast_nonneg (α := ℤ) (w i))

theorem binary_sum (r : ℕ) : (∑ l : Fin r, (2 : ℕ) ^ l.val) = 2^r - 1 := by
  rw [Fin.sum_univ_eq_sum_range]
  have h := geom_sum_mul_add (1 : ℕ) r
  simp only [one_add_one_eq_two, mul_one] at h
  omega

end Erdos1.GroupTransfer
