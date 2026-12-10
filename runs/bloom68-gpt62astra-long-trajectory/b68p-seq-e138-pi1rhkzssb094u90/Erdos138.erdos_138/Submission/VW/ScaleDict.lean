import Submission.VW.ScaleDefs

/-! Growth of the dictionaries on the test lengths. The logarithm in `cap` costs
only a polynomial factor; only `mult` needs the larger, exponential scale. -/

namespace VW

private theorem log_factor_le {A m n p : ℕ} (hp : p ≤ 2 * low A n) :
    Nat.log 2 (p ^ (m ^ 2)) + 3 ≤ ((128 * A + 1) * m ^ 2 + 3) * (n + 1) ^ 4 := by
  have hp₂ : p ≤ 2 ^ (A * (128 * n ^ 4) + 1) := calc
    p ≤ 2 * A ^ (128 * n ^ 4) := hp
    _ ≤ 2 * (2 ^ A) ^ (128 * n ^ 4) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left A.lt_two_pow_self.le _)
    _ = _ := by rw [pow_succ' (2 : ℕ), ← pow_mul]
  have hlog : Nat.log 2 (p ^ (m ^ 2)) ≤ (A * (128 * n ^ 4) + 1) * m ^ 2 := calc
    _ ≤ Nat.log 2 ((2 ^ (A * (128 * n ^ 4) + 1)) ^ (m ^ 2)) :=
      Nat.log_mono_right (Nat.pow_le_pow_left hp₂ _)
    _ = _ := by rw [← pow_mul, Nat.log_pow (by decide)]
  calc
    _ ≤ (A * (128 * n ^ 4) + 1) * m ^ 2 + 3 := Nat.add_le_add_right hlog _
    _ = 128 * A * m ^ 2 * n ^ 4 + (m ^ 2 + 3) * 1 := by ring
    _ ≤ 128 * A * m ^ 2 * (n + 1) ^ 4 + (m ^ 2 + 3) * (n + 1) ^ 4 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) 4))
        (Nat.mul_le_mul_left _ (show 0 < (n + 1) ^ 4 by positivity))
    _ = _ := by ring

private theorem local_base_majorant (k R N : ℕ) :
    k + R + cap k N R + 2 ≤ 102 * (R + 1) * (k + 1) * (Nat.log 2 N + 3) := by
  unfold cap
  ring_nf
  omega

/-- Once `n` dominates the fixed coefficients, the three factors of `cap` have
bounds of degrees 15, 5 and 5 in `n + 1`. -/
private theorem local_base_bound {A m n p : ℕ} (hA : 2 ≤ A) (hm : 0 < m)
    (hn : (128 * A + 1) * m ^ 2 + 3 ≤ n) (hp : p ≤ 2 * low A n) :
    len m n + (len m n) ^ 3 + cap (len m n) (p ^ (m ^ 2)) ((len m n) ^ 3) + 2 ≤
      (n + 1) ^ 26 := by
  let b := n + 1
  let k := len m n
  have hcoef : 102 ≤ 128 * A + 1 := by omega
  have hc : 102 ≤ b := by
    have h := Nat.mul_le_mul hcoef (show 1 ≤ m ^ 2 from pow_pos hm 2)
    dsimp only [b]
    omega
  have hlen : 8 * m ^ 2 ≤ n := by
    have h := Nat.mul_le_mul_right (m ^ 2) (show 8 ≤ 128 * A + 1 by omega)
    omega
  have hk : k + 1 ≤ b ^ 5 := calc
    8 * m ^ 2 * n ^ 4 + 1 ≤ n * n ^ 4 + 1 := Nat.succ_le_succ (Nat.mul_le_mul_right _ hlen)
    _ = n ^ 5 + 1 := by ring
    _ ≤ b ^ 5 := Nat.pow_lt_pow_left (Nat.lt_succ_self n) (by decide)
  have hR : k ^ 3 + 1 ≤ b ^ 15 := calc
    k ^ 3 + 1 ≤ (b ^ 5) ^ 3 := Nat.pow_lt_pow_left (show k < b ^ 5 from hk) (by decide)
    _ = _ := by ring
  have hlog : Nat.log 2 (p ^ (m ^ 2)) + 3 ≤ b ^ 5 := calc
    _ ≤ ((128 * A + 1) * m ^ 2 + 3) * b ^ 4 := log_factor_le hp
    _ ≤ b * b ^ 4 := Nat.mul_le_mul_right _ (hn.trans (Nat.le_succ n))
    _ = _ := by ring
  calc
    _ ≤ 102 * (k ^ 3 + 1) * (k + 1) * (Nat.log 2 (p ^ (m ^ 2)) + 3) :=
      local_base_majorant k (k ^ 3) _
    _ ≤ b * b ^ 15 * b ^ 5 * b ^ 5 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hc hR) hk) hlog
    _ = b ^ 26 := by ring

private theorem mult_le_exp (n : ℕ) : mult n ≤ 2 ^ (n ^ 3) := calc
  n.factorial ^ n ≤ (n ^ n) ^ n := Nat.pow_le_pow_left n.factorial_le_pow _
  _ ≤ ((2 ^ n) ^ n) ^ n := Nat.pow_le_pow_left (Nat.pow_le_pow_left n.lt_two_pow_self.le _) _
  _ = _ := by rw [← pow_mul, ← pow_mul]; congr 1; ring

private theorem total_base_majorant (k L R N : ℕ) :
    k + L * R + R + cap k N R + 2 ≤ (L + 1) * (k + R + cap k N R + 2) := by
  ring_nf
  omega

/-- A single exponent works for both dictionaries, uniformly up to twice the lower scale. -/
theorem dict_supply (A m : ℕ) (hA : 2 ≤ A) (hm : 0 < m) : DictSupply A m := by
  refine ⟨26 * (3 + 21 * m ^ 2), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop ((128 * A + 1) * m ^ 2 + 3)] with n hn
  intro p hp
  let k := len m n
  let R := k ^ 3
  let N := p ^ (m ^ 2)
  have hbase : k + R + cap k N R + 2 ≤ (n + 1) ^ 26 := local_base_bound hA hm hn hp
  constructor
  · calc
      _ ≤ ((n + 1) ^ 26) ^ (3 + 21 * m ^ 2) := Nat.pow_le_pow_left hbase _
      _ = _ := (pow_mul _ _ _).symm
  · let q := 2 ^ (n ^ 3)
    have hbq : n + 1 ≤ q := (show n + 1 ≤ 2 ^ n from n.lt_two_pow_self).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide : 3 ≠ 0) n))
    have hq : 2 ≤ q := (show 2 ≤ n + 1 by omega).trans hbq
    have hL : mult n + 1 ≤ q ^ 2 := by
      have h := mult_le_exp n
      change mult n ≤ q at h
      have hmul := Nat.mul_le_mul_right q hq
      rw [sq]
      omega
    have htotal : k + mult n * R + R + cap k N R + 2 ≤ q ^ 28 := calc
      _ ≤ (mult n + 1) * (k + R + cap k N R + 2) := total_base_majorant k _ R N
      _ ≤ q ^ 2 * q ^ 26 := Nat.mul_le_mul hL (hbase.trans (Nat.pow_le_pow_left hbq _))
      _ = _ := by ring
    calc
      _ ≤ (q ^ 28) ^ (14 * m ^ 2) := Nat.pow_le_pow_left htotal _
      _ = 2 ^ ((28 * (14 * m ^ 2)) * n ^ 3) := by
        dsimp only [q]
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right (n ^ 3) (by omega))

end VW
