import Submission.CounterCore

namespace Erdos1.Counter

/-- The folded binary weight, with alternating sign in its lift modulo `2 ^ L + 1`. -/
def fold (L : ℕ) (j : Fin (L + 1)) : ℤ :=
  (2 * ((2 : ℤ) ^ L + 1) * (-1 : ℤ) ^ j.val - 2 ^ j.val) / 3

private theorem three_mul_fold {L : ℕ} (hev : Even L) (j : Fin (L + 1)) :
    3 * fold L j = 2 * ((2 : ℤ) ^ L + 1) * (-1 : ℤ) ^ j.val - 2 ^ j.val := by
  have ht : (2 : ℤ) ≡ -1 [ZMOD 3] := by decide
  have hL := ht.pow L
  rw [hev.neg_one_pow] at hL
  have hq : 2 * ((2 : ℤ) ^ L + 1) ≡ 1 [ZMOD 3] :=
    ((hL.add_right 1).mul_left 2).trans (by decide)
  unfold fold
  apply Int.mul_ediv_cancel'
  apply Int.ModEq.dvd
  exact (ht.pow j.val).trans (by simpa only [one_mul] using hq.symm.mul_right ((-1) ^ j.val))

theorem fold_bound (L : ℕ) (hL : 4 ≤ L) (hev : Even L) (j : Fin (L + 1)) :
    6 * |fold L j| ≤ 5 * ((2 : ℤ) ^ L + 1) := by
  have hid := three_mul_fold hev j
  have hsize := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hL
  norm_num at hsize
  have hnonneg : 0 ≤ (2 : ℤ) ^ j.val := by positivity
  rcases Nat.even_or_odd j.val with hj | hj
  · rw [hj.neg_one_pow, mul_one] at hid
    have := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (Nat.le_of_lt_succ j.isLt)
    rw [abs_of_nonneg (show 0 ≤ fold L j by omega)]
    omega
  · rw [hj.neg_one_pow, mul_neg_one] at hid
    have hne : j.val ≠ L := fun h => Nat.not_even_iff_odd.mpr hj (by rwa [h])
    have hjlt := lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hne
    have hhalf := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (Nat.succ_le_of_lt hjlt)
    rw [pow_succ] at hhalf
    rw [abs_of_nonpos (show fold L j ≤ 0 by omega)]
    omega

/-- Evaluate a finite string of signed digits, least significant digit first. -/
private def digitSum {n : ℕ} (b : ℤ) (e : Fin n → ℤ) : ℤ :=
  ∑ i, e i * b ^ i.val

private theorem digitSum_head {n : ℕ} (b : ℤ) (e : Fin (n + 1) → ℤ) :
    digitSum b e = e 0 + digitSum b (fun i : Fin n => e i.succ) * b := by
  unfold digitSum
  rw [Fin.sum_univ_succ, Finset.sum_mul]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, mul_assoc]

private theorem digitSum_last {n : ℕ} (b : ℤ) (e : Fin (n + 1) → ℤ) :
    digitSum b e = digitSum b (fun i : Fin n => e i.castSucc) + e (Fin.last n) * b ^ n := by
  simpa only [digitSum, Fin.val_castSucc, Fin.val_last] using
    (Fin.sum_univ_castSucc (fun i => e i * b ^ i.val))

private theorem digitSum_neg {n : ℕ} (b : ℤ) (e : Fin n → ℤ) :
    digitSum b (fun i => -e i) = -digitSum b e := by
  simp [digitSum, Finset.sum_neg_distrib]

private theorem digitSum_bounds {n : ℕ} (e : Fin n → ℤ) (he : ∀ i, |e i| ≤ 1) :
    -((2 : ℤ) ^ n) < digitSum 2 e ∧ digitSum 2 e < (2 : ℤ) ^ n := by
  induction n with
  | zero => simp [digitSum]
  | succ n ih =>
    have := abs_le.mp (he 0)
    have ht := ih (fun i => e i.succ) (fun i => he i.succ)
    rw [digitSum_head, pow_succ]
    omega

private theorem digits_zero_of_sum_zero {n : ℕ} (e : Fin n → ℤ) (he : ∀ i, |e i| ≤ 1)
    (h : digitSum 2 e = 0) : ∀ i, e i = 0 := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [digitSum_head] at h
    have := abs_le.mp (he 0)
    have ht : digitSum 2 (fun i : Fin n => e i.succ) = 0 := by omega
    exact Fin.cases (by omega) (ih _ (fun i => he i.succ) ht)

/-- For a binary sum of one, either the first digit is `1` and the tail is zero,
    or it is `-1` and the tail again represents one. The latter operation swaps
    the two possible values at base `-1`. -/
private theorem alt_of_sum_one {n : ℕ} (e : Fin n → ℤ) (he : ∀ i, |e i| ≤ 1)
    (h : digitSum 2 e = 1) : digitSum (-1) e = 1 ∨ digitSum (-1) e = -2 := by
  induction n with
  | zero => simp [digitSum] at h
  | succ n ih =>
    let t : Fin n → ℤ := fun i => e i.succ
    have ht : ∀ i, |t i| ≤ 1 := fun i => he i.succ
    have hb : e 0 + digitSum 2 t * 2 = 1 := (digitSum_head 2 e).symm.trans h
    have ha : digitSum (-1) e = e 0 + digitSum (-1) t * (-1) := digitSum_head (-1) e
    have := abs_le.mp (he 0)
    obtain h0 | h1 : digitSum 2 t = 0 ∨ digitSum 2 t = 1 := by omega
    · have hzero := digits_zero_of_sum_zero t ht h0
      have : digitSum (-1) t = 0 := by simp [digitSum, hzero]
      omega
    · have := ih t ht h1
      omega

private theorem alt_of_sum_modulus {L : ℕ} (hev : Even L) (e : Fin (L + 1) → ℤ)
    (he : ∀ i, |e i| ≤ 1) (h : digitSum 2 e = (2 : ℤ) ^ L + 1) :
    digitSum (-1) e = 2 ∨ digitSum (-1) e = -1 := by
  let lo : Fin L → ℤ := fun i => e i.castSucc
  have hlo : ∀ i, |lo i| ≤ 1 := fun i => he i.castSucc
  have hb : digitSum 2 lo + e (Fin.last L) * (2 : ℤ) ^ L = (2 : ℤ) ^ L + 1 :=
    (digitSum_last 2 e).symm.trans h
  have hlast : e (Fin.last L) = 1 := by
    have := abs_le.mp (he (Fin.last L))
    have hlt := (digitSum_bounds lo hlo).2
    by_contra hn
    have hnonpos : e (Fin.last L) ≤ 0 := by omega
    have := mul_nonpos_of_nonpos_of_nonneg hnonpos (by positivity : 0 ≤ (2 : ℤ) ^ L)
    omega
  rw [hlast, one_mul] at hb
  have := alt_of_sum_one lo hlo (by omega)
  have ha : digitSum (-1) e = digitSum (-1) lo + 1 := by
    simpa only [lo, hev.neg_one_pow, hlast, one_mul] using digitSum_last (-1) e
  omega

private theorem three_mul_sum_fold {L : ℕ} (hev : Even L) (e : Fin (L + 1) → ℤ) :
    3 * (∑ j, e j * fold L j) =
      2 * ((2 : ℤ) ^ L + 1) * digitSum (-1) e - digitSum 2 e := by
  unfold digitSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_left_comm 3, three_mul_fold hev]
  ring

theorem fold_carry (L : ℕ) (hL : 4 ≤ L) (hev : Even L) :
    Carry ((2 : ℤ) ^ L + 1) (fold L) := by
  intro e he hd
  obtain ⟨z, hz⟩ := hd
  let q : ℤ := 2 ^ L + 1
  change ∑ j, e j * fold L j = q * z at hz
  have hq : 0 < q := calc
    0 < (2 : ℤ) ^ 4 + 1 := by decide
    _ ≤ q := add_le_add_left (pow_le_pow_right₀ (by decide) hL) 1
  -- The binary sum is a multiple of q, with quotient u strictly between -2 and 2.
  let u : ℤ := 2 * digitSum (-1) e - 3 * z
  have hu : digitSum 2 e = q * u := by
    have h := three_mul_sum_fold hev e
    change 3 * (∑ j, e j * fold L j) = 2 * q * digitSum (-1) e - digitSum 2 e at h
    rw [hz] at h
    dsimp only [u]
    linarith only [h]
  have hbd := digitSum_bounds e he
  rw [pow_succ] at hbd
  have hub : q * (-2) < digitSum 2 e ∧ digitSum 2 e < q * 2 := by dsimp [q]; omega
  simp only [hu, mul_lt_mul_iff_right₀ hq] at hub
  by_cases h0 : u = 0
  · have hb : digitSum 2 e = 0 := by simpa only [h0, mul_zero] using hu
    have hzero := digits_zero_of_sum_zero e he hb
    have ha : digitSum (-1) e = 0 := by simp [digitSum, hzero]
    have hz0 : z = 0 := by dsimp only [u] at h0; omega
    exact ⟨z, by simp [hz0], hz, fun _ => hzero⟩
  · have hzunit : z = 1 ∨ z = -1 := by
      obtain hp | hm : u = 1 ∨ u = -1 := by omega
      · have hb : digitSum 2 e = q := by simpa only [hp, mul_one] using hu
        have := alt_of_sum_modulus hev e he hb
        dsimp only [u] at hp
        omega
      · have hb : digitSum 2 (fun i => -e i) = q := by rw [digitSum_neg, hu, hm]; ring
        have ha := alt_of_sum_modulus hev (fun i => -e i) (fun i => by simpa using he i) hb
        rw [digitSum_neg] at ha
        dsimp only [u] at hm
        omega
    refine ⟨z, ?_, hz, ?_⟩ <;> rcases hzunit with h | h <;> simp [h]

end Erdos1.Counter
