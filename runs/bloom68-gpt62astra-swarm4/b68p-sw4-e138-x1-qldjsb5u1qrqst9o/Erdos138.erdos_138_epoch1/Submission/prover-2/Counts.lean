import FormalConjecturesUtil

/-!
# Size estimates for the parameters of Erdős 138

The bound on the number of tags needs `2 * n ^ 30 ≤ 2 ^ n` eventually.
After this comparison, all the exponent bookkeeping takes place in `ℕ`.
-/

namespace AP138.Numeric

open Filter

private theorem eventually_pow_le_two_pow (d : ℕ) : ∀ᶠ n : ℕ in atTop, n ^ d ≤ 2 ^ n := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
  filter_upwards [ht.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with n hn
  have h : (n : ℝ) ^ d ≤ (2 : ℝ) ^ n := by
    simpa only [one_mul] using (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp hn
  exact_mod_cast h

private theorem dyadic_mul {x y a b : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) :
    x * y ≤ 2 ^ (a + b) := by
  rw [pow_add]; exact Nat.mul_le_mul hx hy

private theorem dyadic_pow {x a : ℕ} (hx : x ≤ 2 ^ a) (d : ℕ) : x ^ d ≤ 2 ^ (a * d) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left hx d

private theorem dyadic_succ {x a : ℕ} (hx : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) := by
  rw [pow_succ]
  have := Nat.one_le_two_pow (n := a)
  omega

private theorem dyadic_weaken {x a b : ℕ} (hx : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b :=
  hx.trans (Nat.pow_le_pow_right (by decide) hab)

/-- The six coordinates of a word code cost at most `n ^ 2` bits per digit. -/
private theorem word_bound {n k R : ℕ} (hn : 24 ≤ n) (hk : k + 1 ≤ 2 ^ n) (hR : R ≤ 2 ^ n) :
    (((k + 1) * (R + 1) + 1) ^ 6) ^ (n ^ 12) ≤ 2 ^ (n ^ 14) := by
  have hcode := dyadic_pow (dyadic_succ (dyadic_mul hk (dyadic_succ hR))) 6
  have hbits : (n + (n + 1) + 1) * 6 ≤ n ^ 2 := calc
    _ ≤ 24 * n := by omega
    _ ≤ n * n := Nat.mul_le_mul_right n hn
    _ = _ := (pow_two n).symm
  rw [show n ^ 14 = n ^ 2 * n ^ 12 from pow_add n 2 12]
  exact dyadic_pow (dyadic_weaken hcode hbits) (n ^ 12)

/-- Simultaneous dyadic bounds for the word, tag, ambient interval, and template counts.
The upper bounds on `N` and `Xtrue` use the same explicit coefficient `200 * (b + 1)`. -/
theorem counts (b : ℕ) (hb : 2 ≤ b) : ∀ᶠ n : ℕ in atTop,
    let k := n ^ 30
    let m := n ^ 12
    let R := 2 * k
    let U := b ^ (n ^ 18)
    let N := (R * U) ^ m
    let M := 1 + m * (R * U) ^ 2
    let Z := R ^ m
    let Q := 2 ^ (n ^ 14)
    let P := (((k + 1) * (R + 1) + 1) ^ 6) ^ m
    let Xmod := Z * (k + 1) * (Q + 1) ^ 3
    let Xtrue := Z * (k + 1) * (4 * M + 3) ^ 3
    P ≤ 2 ^ (n ^ 14) ∧ Z ≤ 2 ^ (n ^ 13) ∧ M < 2 ^ (n ^ 20) ∧
      b ^ k ≤ N ∧ N ≤ 2 ^ (200 * (b + 1) * k) ∧
      Xmod ≤ 2 ^ (16 * n ^ 14) ∧ Xtrue ≤ 2 ^ (200 * (b + 1) * n ^ 18) := by
  filter_upwards [eventually_ge_atTop (12 * b), eventually_pow_le_two_pow 31] with n hn h31
  intro k m R U N M Z Q P Xmod Xtrue
  have hn24 : 24 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hk0 : 0 < k := pow_pos hn0 _
  have hR : R ≤ 2 ^ n := calc
    R ≤ n * n ^ 30 := Nat.mul_le_mul_right k (by omega)
    _ = n ^ 31 := (pow_succ' n 30).symm
    _ ≤ _ := h31
  have hk : k + 1 ≤ 2 ^ n := (show k + 1 ≤ R by dsimp only [R]; omega).trans hR
  have hZ : Z ≤ 2 ^ (n ^ 13) := by
    simpa only [m, ← pow_succ'] using dyadic_pow hR m
  have hm : m ≤ 2 ^ n :=
    (Nat.pow_le_pow_right hn0 (by decide : 12 ≤ 30)).trans (by omega : k ≤ 2 ^ n)

  -- One digit is bounded by `2 ^ E` and there are `m` digits.
  let E := (b + 1) * n ^ 18
  have h18E : n ^ 18 ≤ E := Nat.le_mul_of_pos_left _ (Nat.succ_pos b)
  have hn18 : n ≤ n ^ 18 := Nat.le_self_pow (by decide) n
  have hnE := hn18.trans h18E
  have hU : U ≤ 2 ^ (b * n ^ 18) := dyadic_pow Nat.lt_two_pow_self.le _
  have hB : R * U ≤ 2 ^ E := by
    apply dyadic_weaken (dyadic_mul hR hU)
    dsimp only [E]; rw [add_mul, one_mul]; omega
  have hNlo : b ^ k ≤ N := calc
    b ^ k = U ^ m := by dsimp only [U, k, m]; rw [← pow_mul, ← pow_add]
    _ ≤ N := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left U (by dsimp only [R]; omega)) m
  have hNhi : N ≤ 2 ^ (200 * (b + 1) * k) := by
    apply dyadic_weaken (dyadic_pow hB m)
    dsimp only [E, m, k]; rw [mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_right _ (by omega)

  -- Keep the finer bound on `M` for `Xtrue`; only the prime-divisor step uses `n ^ 20`.
  have hM : M ≤ 2 ^ (4 * E) := by
    change 1 + m * (R * U) ^ 2 ≤ _
    rw [Nat.add_comm 1]
    apply dyadic_weaken (dyadic_succ (dyadic_mul hm (dyadic_pow hB 2)))
    omega
  have hMlt : M < 2 ^ (n ^ 20) := by
    apply hM.trans_lt (Nat.pow_lt_pow_right (by decide) ?_)
    calc
      4 * E = (4 * (b + 1)) * n ^ 18 := (mul_assoc _ _ _).symm
      _ < n ^ 2 * n ^ 18 := Nat.mul_lt_mul_of_pos_right
        ((show 4 * (b + 1) < n by omega).trans_le (Nat.le_self_pow (by decide) n)) (pow_pos hn0 _)
      _ = n ^ 20 := (pow_add n 2 18).symm

  refine ⟨word_bound hn24 hk hR, hZ, hMlt, hNlo, hNhi, ?_, ?_⟩
  · have hQ : Q ≤ 2 ^ (n ^ 14) := le_rfl
    apply dyadic_weaken (dyadic_mul (dyadic_mul hZ hk) (dyadic_pow (dyadic_succ hQ) 3))
    have := Nat.pow_le_pow_right hn0 (by decide : 13 ≤ 14)
    have := Nat.le_self_pow (by decide : 14 ≠ 0) n
    omega
  · have hM' : 4 * M + 3 ≤ 2 ^ (4 * E + 3) := by
      rw [pow_add, show (2 : ℕ) ^ 3 = 8 by decide]
      have := Nat.one_le_two_pow (n := 4 * E)
      omega
    apply dyadic_weaken (dyadic_mul (dyadic_mul hZ hk) (dyadic_pow hM' 3))
    have h13E := (Nat.pow_le_pow_right hn0 (by decide : 13 ≤ 18)).trans h18E
    calc
      _ ≤ 200 * E := by omega
      _ = _ := (mul_assoc 200 (b + 1) _).symm

end AP138.Numeric
