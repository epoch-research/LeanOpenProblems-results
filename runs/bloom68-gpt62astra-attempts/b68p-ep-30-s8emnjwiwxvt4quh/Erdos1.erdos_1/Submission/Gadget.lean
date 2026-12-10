import Submission.Base

/-!
# The bit-splitting block

For even `n`, put `q = 2^n + 1`. Use the `n+1` signed weights
`w_i = (2^i - 2*q*(-1)^i)/3`, for `0 ≤ i ≤ n`, then take absolute values.
The congruence `2 ≡ -1 [ZMOD 3]` makes these integers. Each magnitude is at
most `5*q/6`: in particular the positive weights occur only at odd indices,
which are strictly below `n`.

For a ternary coefficient string with polynomial `p`, its weighted sum is
`(p(2) - 2*q*p(-1))/3`. If this is divisible by `q` then so is `p(2)`.
The only possibilities are `0, q, -q`. The zero case requires the zero string.
In the case `p(2) = q`, the top digit is one and the lower string represents
one in signed binary. The alternating sum of that lower string is `1` or `-2`,
so `p(-1)` is `2` or `-1`; the weighted sum is *exactly* `-q` or `q`.
Negation handles `p(2) = -q`. Thus at multiples of `q` the entire block can
play the role of a single binary digit in a larger construction.
-/

namespace SplitDSS

/-- Evaluate a string of signed digits in base `x`, least significant digit first. -/
private def digitSum {n : ℕ} (x : ℤ) (c : Fin n → ℤ) : ℤ :=
  ∑ i, c i * x ^ i.val

private lemma digitSum_first {n : ℕ} (x : ℤ) (c : Fin (n + 1) → ℤ) :
    digitSum x c = c 0 + digitSum x (fun i : Fin n ↦ c i.succ) * x := by
  unfold digitSum
  rw [Fin.sum_univ_succ, Finset.sum_mul]
  simp [pow_succ, mul_assoc]

private lemma digitSum_last {n : ℕ} (x : ℤ) (c : Fin (n + 1) → ℤ) :
    digitSum x c = digitSum x (fun i : Fin n ↦ c i.castSucc) + c (Fin.last n) * x ^ n := by
  unfold digitSum
  rw [Fin.sum_univ_castSucc]
  simp

private lemma digitSum_neg {n : ℕ} (x : ℤ) (c : Fin n → ℤ) :
    digitSum x (fun i ↦ -c i) = -digitSum x c := by simp [digitSum, Finset.sum_neg_distrib]

private lemma tri_neg {z : ℤ} (hz : Tri z) : Tri (-z) := by
  rcases hz with h | h | h <;> simp [h, Tri]

/-- The geometric bound, in strict form to include the empty string. -/
private lemma digitSum_range {n : ℕ} (c : Fin n → ℤ) (hc : ∀ i, Tri (c i)) :
    -(2 : ℤ) ^ n < digitSum 2 c ∧ digitSum 2 c < 2 ^ n := by
  induction n with
  | zero => simp [digitSum]
  | succ n ih =>
    have ht := ih (fun i ↦ c i.succ) (fun i ↦ hc i.succ)
    rw [digitSum_first, pow_succ]
    rcases hc 0 with h | h | h <;> omega

private lemma zero_digits {n : ℕ} (c : Fin n → ℤ) (hc : ∀ i, Tri (c i))
    (hd : digitSum 2 c = 0) : ∀ i, c i = 0 := by
  induction n with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ n ih =>
    rw [digitSum_first] at hd
    have h0 : c 0 = 0 := by rcases hc 0 with h | h | h <;> omega
    have ht : digitSum 2 (fun i : Fin n ↦ c i.succ) = 0 := by omega
    exact Fin.cases h0 (ih (fun i ↦ c i.succ) (fun i ↦ hc i.succ) ht)

/-- A ternary string representing one has alternating sum either one or minus two. -/
private lemma alt_of_one {n : ℕ} (c : Fin n → ℤ) (hc : ∀ i, Tri (c i))
    (hd : digitSum 2 c = 1) : digitSum (-1) c = 1 ∨ digitSum (-1) c = -2 := by
  induction n with
  | zero => simp [digitSum] at hd
  | succ n ih =>
    rw [digitSum_first] at hd ⊢
    rcases hc 0 with h | h | h
    · have ht : digitSum 2 (fun i : Fin n ↦ c i.succ) = 1 := by omega
      have ha := ih (fun i ↦ c i.succ) (fun i ↦ hc i.succ) ht
      omega
    · omega
    · have ht : digitSum 2 (fun i : Fin n ↦ c i.succ) = 0 := by omega
      have hz := zero_digits (fun i ↦ c i.succ) (fun i ↦ hc i.succ) ht
      have ha : digitSum (-1) (fun i : Fin n ↦ c i.succ) = 0 := by simp [digitSum, hz]
      omega

/-- At horizontal sum `2^n + 1`, the high digit is one and the low digits represent one. -/
private lemma alt_of_modulus {n : ℕ} (hn : Even n) (c : Fin (n + 1) → ℤ)
    (hc : ∀ i, Tri (c i)) (hd : digitSum 2 c = 2 ^ n + 1) :
    digitSum (-1) c = 2 ∨ digitSum (-1) c = -1 := by
  have hr := digitSum_range (fun i : Fin n ↦ c i.castSucc) (fun i ↦ hc i.castSucc)
  have hp : 0 < (2 : ℤ) ^ n := by positivity
  rw [digitSum_last] at hd
  have htop : c (Fin.last n) = 1 := by
    rcases hc (Fin.last n) with h | h | h <;> rw [h] at hd <;> simp at hd <;> omega
  rw [htop, one_mul] at hd
  have hl : digitSum 2 (fun i : Fin n ↦ c i.castSucc) = 1 := by omega
  have ha := alt_of_one (fun i ↦ c i.castSucc) (fun i ↦ hc i.castSucc) hl
  rw [digitSum_last, htop, hn.neg_one_pow, one_mul]
  omega

private def modulus (n : ℕ) : ℤ := 2 ^ n + 1

private def weight (n i : ℕ) : ℤ := (2 ^ i - (-1) ^ i * (2 * modulus n)) / 3

private lemma two_mod_three (i : ℕ) : (2 : ℤ) ^ i ≡ (-1) ^ i [ZMOD 3] :=
  (show (2 : ℤ) ≡ -1 [ZMOD 3] by decide).pow i

/-- Since `n` is even, the numerator of each weight is exactly divisible by three. -/
private lemma weight_spec {n : ℕ} (hn : Even n) (i : ℕ) :
    3 * weight n i = 2 ^ i - (-1) ^ i * (2 * modulus n) := by
  have hq : modulus n ≡ 2 [ZMOD 3] := by
    simpa [modulus, hn.neg_one_pow] using (two_mod_three n).add_right 1
  have h2q : 2 * modulus n ≡ 1 [ZMOD 3] := (hq.mul_left 2).trans (by decide)
  have hh : (-1 : ℤ) ^ i * (2 * modulus n) ≡ 2 ^ i [ZMOD 3] := calc
    _ ≡ (-1 : ℤ) ^ i * 1 [ZMOD 3] := h2q.mul_left _
    _ = (-1 : ℤ) ^ i := mul_one _
    _ ≡ 2 ^ i [ZMOD 3] := (two_mod_three i).symm
  exact Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp hh)

private lemma weight_size {n i : ℕ} (hn : Even n) (hi : i ≤ n) :
    weight n i ≠ 0 ∧ 6 * |weight n i| ≤ 5 * modulus n := by
  have hw := weight_spec hn i
  have hp : 0 < (2 : ℤ) ^ i := by positivity
  have hq : 0 < modulus n := by unfold modulus; positivity
  have hb := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hi
  rcases neg_one_pow_eq_or ℤ i with ha | ha
  · rw [ha, one_mul] at hw
    have hlt : (2 : ℤ) ^ i < modulus n := by unfold modulus; omega
    have hwneg : weight n i < 0 := by omega
    exact ⟨hwneg.ne, by rw [abs_of_neg hwneg]; omega⟩
  · have hne : i ≠ n := by
      rintro rfl
      rw [hn.neg_one_pow] at ha
      norm_num at ha
    have hb' := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (Nat.succ_le_of_lt (lt_of_le_of_ne hi hne))
    rw [pow_succ] at hb'
    have hhalf : 2 * (2 : ℤ) ^ i ≤ modulus n := by unfold modulus; omega
    rw [ha, neg_one_mul] at hw
    have hwpos : 0 < weight n i := by omega
    exact ⟨hwpos.ne', by rw [abs_of_pos hwpos]; omega⟩

private def signedSum {n : ℕ} (c : Fin (n + 1) → ℤ) : ℤ := ∑ i, c i * weight n i.val

private lemma signedSum_neg {n : ℕ} (c : Fin (n + 1) → ℤ) :
    signedSum (fun i ↦ -c i) = -signedSum c := by simp [signedSum, Finset.sum_neg_distrib]

private lemma signedSum_identity {n : ℕ} (hn : Even n) (c : Fin (n + 1) → ℤ) :
    3 * signedSum c = digitSum 2 c - (2 * modulus n) * digitSum (-1) c := by
  simp only [signedSum, digitSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  linear_combination c i * weight_spec hn i.val

private lemma horizontal_cases {n : ℕ} (c : Fin (n + 1) → ℤ) (hc : ∀ i, Tri (c i))
    (hd : modulus n ∣ digitSum 2 c) :
    digitSum 2 c = 0 ∨ digitSum 2 c = modulus n ∨ digitSum 2 c = -modulus n := by
  obtain ⟨k, hk⟩ := hd
  have hr := digitSum_range c hc
  rw [pow_succ] at hr
  have hsmall : modulus n * (-2) < modulus n * k ∧ modulus n * k < modulus n * 2 := by
    rw [← hk]
    unfold modulus
    omega
  have hq : 0 < modulus n := by unfold modulus; positivity
  have hlo := (mul_lt_mul_iff_right₀ hq).mp hsmall.1
  have hhi := (mul_lt_mul_iff_right₀ hq).mp hsmall.2
  have ht : Tri k := by unfold Tri; omega
  rcases ht with h | h | h <;> simp [hk, h]

private lemma signedSum_at_modulus {n : ℕ} (hn : Even n) (c : Fin (n + 1) → ℤ)
    (hc : ∀ i, Tri (c i)) (hd : digitSum 2 c = modulus n) :
    signedSum c = modulus n ∨ signedSum c = -modulus n := by
  have hv := signedSum_identity hn c
  rw [hd] at hv
  rcases alt_of_modulus hn c hc hd with ha | ha <;> rw [ha] at hv <;> omega

private lemma reduce_signed {n : ℕ} (hn : Even n) (c : Fin (n + 1) → ℤ) (hc : ∀ i, Tri (c i))
    (hd : modulus n ∣ signedSum c) :
    ∃ k : ℤ, Tri k ∧ signedSum c = modulus n * k ∧ (k = 0 → ∀ i, c i = 0) := by
  obtain ⟨u, hu⟩ := hd
  have hh : modulus n ∣ digitSum 2 c := by
    refine ⟨3 * u + 2 * digitSum (-1) c, ?_⟩
    linear_combination 3 * hu - signedSum_identity hn c
  by_cases h0 : digitSum 2 c = 0
  · have hz := zero_digits c hc h0
    exact ⟨0, Or.inr (Or.inl rfl), by simp [signedSum, hz], fun _ ↦ hz⟩
  have hv : signedSum c = modulus n ∨ signedSum c = -modulus n := by
    rcases (horizontal_cases c hc hh).resolve_left h0 with hp | hm
    · exact signedSum_at_modulus hn c hc hp
    · have hneg : digitSum 2 (fun i ↦ -c i) = modulus n := by rw [digitSum_neg, hm, neg_neg]
      have h := signedSum_at_modulus hn (fun i ↦ -c i) (fun i ↦ tri_neg (hc i)) hneg
      rw [signedSum_neg] at h
      omega
  rcases hv with h | h
  · exact ⟨1, Or.inr (Or.inr rfl), by simpa using h, by norm_num⟩
  · exact ⟨-1, Or.inl rfl, by simpa using h, by norm_num⟩

/-- Taking absolute values of the weights just flips some ternary coefficients. -/
private def evenBlock (n : ℕ) (hn : Even n) : Block (n + 1) (2 ^ n + 1) where
  b i := (weight n i.val).natAbs
  pos i := Int.natAbs_pos.mpr (weight_size hn (Nat.le_of_lt_succ i.isLt)).1
  bound i := by
    have hb := (weight_size hn (Nat.le_of_lt_succ i.isLt)).2
    rw [← Int.natCast_natAbs] at hb
    unfold modulus at hb
    exact_mod_cast hb
  reduce c hc hd := by
    let e (i : Fin (n + 1)) : ℤ := if 0 ≤ weight n i.val then c i else -c i
    have he (i : Fin (n + 1)) : Tri (e i) := by
      dsimp only [e]
      split <;> first | exact hc i | exact tri_neg (hc i)
    have hs : (∑ i, c i * ((weight n i.val).natAbs : ℤ)) = signedSum e := by
      unfold signedSum
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Int.natCast_natAbs]
      dsimp only [e]
      split
      next h => rw [abs_of_nonneg h]
      next h => rw [abs_of_neg (lt_of_not_ge h), mul_neg, neg_mul]
    have hq : ((2 ^ n + 1 : ℕ) : ℤ) = modulus n := by simp [modulus]
    rw [hs, hq] at hd ⊢
    obtain ⟨k, hk, hsum, hz⟩ := reduce_signed hn e he hd
    refine ⟨k, hk, hsum, fun h i ↦ ?_⟩
    have hi := hz h i
    dsimp only [e] at hi
    split at hi <;> simpa using hi

/-- A block of `bits t` weights at the Fermat modulus. -/
noncomputable def gadget (t : ℕ) (ht : 2 ≤ t) : Block (bits t) (Nat.fermatNumber t) :=
  evenBlock (2 ^ t) (even_two.pow_of_ne_zero (by omega))

end SplitDSS
