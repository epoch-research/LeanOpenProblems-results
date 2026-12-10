import FormalConjecturesUtil

/-! # Digit coordinates and their carries along arithmetic progressions -/

namespace E138.Dig

/-- The digit in position `i`, counting from the units digit at `i = 0`. -/
def dig (B i n : ℕ) : ℕ := n / B ^ i % B

/-- The carry into position `i` when adding `t` copies of `d` to `a`. -/
def car (B i a d t : ℕ) : ℕ := (a % B ^ i + t * (d % B ^ i)) / B ^ i

def radix (k : ℕ) : ℕ := 8 * k ^ 2 + 1

def L (B m k n : ℕ) : ℕ := ∑ i : Fin m, radix k ^ i.val * dig B i.val n

def Q (B m n : ℕ) : ℕ := ∑ i : Fin m, (dig B i.val n) ^ 2

lemma dig_plus_quot (B i n : ℕ) :
    dig B i n + B * (n / B ^ (i + 1)) = n / B ^ i := by
  simpa only [dig, pow_succ, ← Nat.div_div_eq_div_mul] using Nat.mod_add_div (n / B ^ i) B

lemma dig_int (B i n : ℕ) :
    (dig B i n : ℤ) = (n / B ^ i : ℕ) - (B : ℤ) * (n / B ^ (i + 1) : ℕ) := by
  apply eq_sub_of_add_eq
  exact_mod_cast dig_plus_quot B i n

lemma quot_add_mul {B i a d t : ℕ} (hB : 0 < B) :
    (a + t * d) / B ^ i = a / B ^ i + t * (d / B ^ i) + car B i a d t := by
  let M := B ^ i
  have hM : 0 < M := pow_pos hB i
  change (a + t * d) / M = a / M + t * (d / M) + (a % M + t * (d % M)) / M
  have hadd : a + t * d = (a % M + t * (d % M)) + M * (a / M + t * (d / M)) := by
    calc
      _ = (a % M + M * (a / M)) + t * (d % M + M * (d / M)) := by rw [Nat.mod_add_div, Nat.mod_add_div]
      _ = _ := by ring
  rw [hadd, Nat.add_mul_div_left _ _ hM, add_comm]

lemma dig_add_mul {B i a d t : ℕ} (hB : 0 < B) :
    (dig B i (a + t * d) : ℤ) = dig B i a + (t : ℤ) * dig B i d
      + car B i a d t - (B : ℤ) * car B (i + 1) a d t := by
  rw [dig_int B i (a + t*d), dig_int B i a, dig_int B i d, quot_add_mul hB, quot_add_mul hB]
  push_cast
  ring

lemma car_le_t {B i a d t : ℕ} (hB : 0 < B) : car B i a d t ≤ t := by
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (pow_pos hB _)).2
  have h₁ := Nat.mod_lt a (pow_pos hB i)
  have h₂ := Nat.mod_lt d (pow_pos hB i)
  calc a % B ^ i + t * (d % B ^ i) ≤ a % B ^ i + t * B ^ i := by gcongr
       _ < (t + 1) * B ^ i := by simpa only [add_mul, one_mul, add_comm (t * B ^ i)] using Nat.add_lt_add_right h₁ (t * B ^ i)

lemma car_zero (B a d t : ℕ) : car B 0 a d t = 0 := by simp [car, Nat.mod_one]

lemma car_zero_of_lt {B m a d t : ℕ} (hn : a + t * d < B ^ m) :
    car B m a d t = 0 := by
  unfold car
  apply Nat.div_eq_of_lt
  apply lt_of_le_of_lt _ hn
  exact Nat.add_le_add (Nat.mod_le _ _) (Nat.mul_le_mul_left _ (Nat.mod_le _ _))

private lemma weighted_digits (B m n : ℕ) : (∑ i : Fin m, B ^ i.val * dig B i.val n)
    + B ^ m * (n / B ^ m) = n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    calc _ = (∑ i : Fin m, B ^ i.val * dig B i.val n) + B^m * (dig B m n + B * (n / B ^ (m+1))) := by ring
         _ = n := by rw [dig_plus_quot]; exact ih

lemma dig_sum_decode {B m n : ℕ} (hn : n < B ^ m) :
    (∑ i : Fin m, B ^ i.val * dig B i.val n) = n := by
  simpa only [Nat.div_eq_of_lt hn, mul_zero, add_zero] using weighted_digits B m n

lemma L_succ (B m k n : ℕ) : L B (m+1) k n = L B m k n + radix k ^ m * dig B m n := by
  simp only [L, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]

private lemma label_aux {B m k a d t : ℕ} (hB : 0 < B) :
    (L B m k (a + t * d) : ℤ) + (radix k : ℤ) ^ m * car B m a d t =
      L B m k a + (t : ℤ) * L B m k d + ((radix k : ℤ) - B) *
        (∑ j : Fin m, (radix k : ℤ) ^ j.val * car B (j.val + 1) a d t) := by
  induction m with
  | zero => simp [L, car_zero]
  | succ m ih =>
    simp only [L_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Fin.sum_univ_castSucc,
      Fin.val_castSucc, Fin.val_last]
    linear_combination ih + ((radix k : ℤ) ^ m) * (dig_add_mul (i := m) (a := a) (d := d) (t := t) hB)

lemma label_eq {B m k a d t : ℕ} (hB : 0 < B) (hn : a + t*d < B^m) :
    (L B m k (a + t * d) : ℤ) = L B m k a + (t : ℤ) * L B m k d + ((radix k : ℤ) - B) *
      (∑ j : Fin m, (radix k : ℤ) ^ j.val * car B (j.val + 1) a d t) := by
  simpa only [car_zero_of_lt hn, Nat.cast_zero, mul_zero, add_zero] using
    (label_aux (B := B) (m := m) (k := k) (a := a) (d := d) (t := t) hB)

end E138.Dig
