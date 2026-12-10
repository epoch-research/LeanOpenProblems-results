import FormalConjecturesUtil

/-!
# Fixed scales for the owned-spoke decomposition argument

This file contains only exact natural-number scale arithmetic.  It does not
assert a graph decomposition theorem.  Keeping the outer powers opaque avoids
evaluating the extremely large, but fixed, initial scale.
-/

namespace OwnedBankScales

/-- The double-exponential scale, with its exponent kept symbolic. -/
def tower (e : ℕ) : ℕ := 2 ^ (2 ^ e)

lemma tower_pos (e : ℕ) : 0 < tower e := by
  exact Nat.pow_pos (by decide)

lemma two_le_tower (e : ℕ) : 2 ≤ tower e := by
  have h : 1 ≤ 2 ^ e := Nat.pow_pos (by decide)
  simpa only [tower, pow_one] using (Nat.pow_le_pow_right (n := 2) (by decide) h)

lemma tower_mono : Monotone tower := by
  intro i j hij
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hij)

lemma tower_strictMono : StrictMono tower := by
  intro i j hij
  exact Nat.pow_lt_pow_right (by decide) (Nat.pow_lt_pow_right (by decide) hij)

lemma tower_add (e c : ℕ) : tower (e + c) = tower e ^ (2 ^ c) := by
  unfold tower
  rw [pow_add, pow_mul]

lemma tower_succ (e : ℕ) : tower (e + 1) = tower e ^ 2 := by
  simpa only [pow_one] using tower_add e 1

lemma tower_le_pow (e : ℕ) {c : ℕ} (hc : 0 < c) : tower e ≤ tower e ^ c := by
  exact Nat.le_pow hc

/-- Original-degree upper scale. -/
def D (j : ℕ) : ℕ := tower (j + 20)

/-- Fresh-bank reserve scale. -/
def R (j : ℕ) : ℕ := tower (j + 18)

/-- Comparable-piece peeling threshold. -/
def t (j : ℕ) : ℕ := tower (j + 10)

/-- Denominator of the sampling probability for pool `j`. -/
def poolDenom (j : ℕ) : ℕ := tower (j + 17)

lemma D_pos (j : ℕ) : 0 < D j := tower_pos _
lemma R_pos (j : ℕ) : 0 < R j := tower_pos _
lemma t_pos (j : ℕ) : 0 < t j := tower_pos _
lemma poolDenom_pos (j : ℕ) : 0 < poolDenom j := tower_pos _

lemma two_le_D (j : ℕ) : 2 ≤ D j := two_le_tower _
lemma two_le_R (j : ℕ) : 2 ≤ R j := two_le_tower _
lemma two_le_t (j : ℕ) : 2 ≤ t j := two_le_tower _

lemma D_mono : Monotone D := by
  intro i j hij
  exact tower_mono (by omega)

lemma R_mono : Monotone R := by
  intro i j hij
  exact tower_mono (by omega)

lemma t_mono : Monotone t := by
  intro i j hij
  exact tower_mono (by omega)

lemma D_succ (j : ℕ) : D (j + 1) = D j ^ 2 := by
  unfold D
  convert tower_succ (j + 20) using 1

lemma R_succ (j : ℕ) : R (j + 1) = R j ^ 2 := by
  unfold R
  convert tower_succ (j + 18) using 1

lemma t_succ (j : ℕ) : t (j + 1) = t j ^ 2 := by
  unfold t
  convert tower_succ (j + 10) using 1

lemma D_eq_R_pow_four (j : ℕ) : D j = R j ^ 4 := by
  unfold D R
  convert tower_add (j + 18) 2 using 1
  norm_num

lemma D_eq_poolDenom_pow_eight (j : ℕ) : D j = poolDenom j ^ 8 := by
  unfold D poolDenom
  convert tower_add (j + 17) 3 using 1
  norm_num

lemma D_eq_t_pow_1024 (j : ℕ) : D j = t j ^ 1024 := by
  unfold D t
  convert tower_add (j + 10) 10 using 1
  norm_num

lemma R_eq_t_pow_256 (j : ℕ) : R j = t j ^ 256 := by
  unfold R t
  convert tower_add (j + 10) 8 using 1
  norm_num

lemma R_add_six (j : ℕ) : R (j + 6) = D j ^ 16 := by
  unfold R D
  convert tower_add (j + 20) 4 using 1
  norm_num

lemma comparable_core_power (j : ℕ) : D (j + 5) = t j ^ 32768 := by
  unfold D t
  convert tower_add (j + 10) 15 using 1
  norm_num

lemma far_power_le_R {j k : ℕ} (h : j + 6 ≤ k) : D j ^ 16 ≤ R k := by
  rw [← R_add_six]
  exact R_mono h

/-- A small explicit polynomial margin, applied only to symbolic positive bases. -/
lemma square_margin {x : ℕ} (hx : 2 ≤ x) : 8192 * x ^ 2 + 3 ≤ x ^ 16 := by
  have hp : 16384 ≤ x ^ 14 := by
    have := Nat.pow_le_pow_left hx 14
    norm_num at this ⊢
    exact this
  have hx2 : 1 ≤ x ^ 2 := by nlinarith
  calc
    8192 * x ^ 2 + 3 ≤ 16384 * x ^ 2 := by omega
    _ ≤ x ^ 14 * x ^ 2 := Nat.mul_le_mul_right (x ^ 2) hp
    _ = x ^ 16 := by rw [← pow_add]

lemma comparable_list_margin (j : ℕ) : 8192 * t j ^ 2 + 3 ≤ R j := by
  calc
    8192 * t j ^ 2 + 3 ≤ t j ^ 16 := square_margin (two_le_t j)
    _ ≤ t j ^ 256 := Nat.pow_le_pow_right (t_pos j) (by decide)
    _ = R j := (R_eq_t_pow_256 j).symm

lemma far_list_margin {j k : ℕ} (h : j + 6 ≤ k) :
    4096 * D j ^ 2 + 3 ≤ R k := by
  have hm := square_margin (two_le_D j)
  have hp := far_power_le_R h
  omega

lemma comparable_twice_use_le_R (k : ℕ) : 24 * t k ^ 2 ≤ R k := by
  have := comparable_list_margin k
  omega

lemma far_twice_use_le_R {k : ℕ} (hk : 6 ≤ k) : 4 * D (k - 6) ^ 2 ≤ R k := by
  have := far_list_margin (j := k - 6) (k := k) (by omega)
  omega

lemma total_bank_use_le_R {k : ℕ} (hk : 6 ≤ k) :
    12 * t k ^ 2 + 2 * D (k - 6) ^ 2 ≤ R k := by
  have h₁ := comparable_twice_use_le_R k
  have h₂ := far_twice_use_le_R hk
  omega

lemma sum_le_twice_last (a : ℕ → ℕ) (hstep : ∀ i, 2 * a i ≤ a (i + 1))
    (m : ℕ) : (∑ i ∈ Finset.range (m + 1), a i) ≤ 2 * a m := by
  induction m with
  | zero => simp only [Nat.zero_add, Finset.sum_range_one]; omega
  | succ m ih =>
      rw [Finset.sum_range_succ]
      have hs := hstep m
      omega

lemma twice_sq_le_sq_sq {x : ℕ} (hx : 2 ≤ x) : 2 * x ^ 2 ≤ (x ^ 2) ^ 2 := by
  have hs : 2 ≤ x ^ 2 := hx.trans (Nat.le_pow (a := x) (b := 2) (by decide))
  have hm : 2 * x ^ 2 ≤ x ^ 2 * x ^ 2 := Nat.mul_le_mul_right (x ^ 2) hs
  exact hm.trans_eq (pow_two (x ^ 2)).symm

lemma D_sq_growth (m : ℕ) : 2 * D m ^ 2 ≤ D (m + 1) ^ 2 := by
  calc
    2 * D m ^ 2 ≤ (D m ^ 2) ^ 2 := twice_sq_le_sq_sq (two_le_D m)
    _ = D (m + 1) ^ 2 := congrArg (fun x : ℕ => x ^ 2) (D_succ m).symm

lemma sum_D_sq_le (m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), D i ^ 2) ≤ 2 * D m ^ 2 := by
  exact sum_le_twice_last (fun i => D i ^ 2) D_sq_growth m

lemma sum_far_bank_use_le {k : ℕ} (hk : 6 ≤ k) :
    12 * t k ^ 2 + (∑ i ∈ Finset.range (k - 6 + 1), D i ^ 2) ≤ R k := by
  have hs := sum_D_sq_le (k - 6)
  have hb := total_bank_use_le_R hk
  omega

lemma fresh_bank_after_use {initial used k : ℕ}
    (hi : 8 * R k ≤ initial) (hu : used ≤ R k) :
    7 * R k ≤ initial - used := by omega

lemma fresh_comparable_candidates {initial used j k : ℕ}
    (hi : 8 * R k ≤ initial) (hu : used ≤ R k) (hjk : j ≤ k) :
    8192 * t j ^ 2 + 3 ≤ initial - used := by
  have hf := fresh_bank_after_use hi hu
  have hm := (comparable_list_margin j).trans (R_mono hjk)
  omega

lemma fresh_far_candidates {initial used j k : ℕ}
    (hi : 8 * R k ≤ initial) (hu : used ≤ R k) (hjk : j + 6 ≤ k) :
    4096 * D j ^ 2 + 3 ≤ initial - used := by
  have hf := fresh_bank_after_use hi hu
  have hm := far_list_margin hjk
  omega

lemma sum_D_sq_subset_le {s : Finset ℕ} {m : ℕ}
    (hs : ∀ i ∈ s, i ≤ m) : (∑ i ∈ s, D i ^ 2) ≤ 2 * D m ^ 2 := by
  have hsub : s ⊆ Finset.range (m + 1) := by
    intro i hi
    exact Finset.mem_range.mpr (by have := hs i hi; omega)
  exact (Finset.sum_le_sum_of_subset hsub).trans (sum_D_sq_le m)

lemma comparable_use_le {s : Finset ℕ} {k : ℕ}
    (hc : s.card ≤ 6) (hs : ∀ i ∈ s, i ≤ k) :
    (∑ i ∈ s, 2 * t i ^ 2) ≤ 12 * t k ^ 2 := by
  calc
    (∑ i ∈ s, 2 * t i ^ 2) ≤ ∑ _i ∈ s, 2 * t k ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (t_mono (hs i hi)) 2)
    _ = s.card * (2 * t k ^ 2) := Finset.sum_const_nat (by intros; rfl)
    _ ≤ 6 * (2 * t k ^ 2) := Nat.mul_le_mul_right _ hc
    _ = 12 * t k ^ 2 := by ring

lemma comparable_indices_card_le (k : ℕ) : (Finset.Icc (k - 5) k).card ≤ 6 := by
  rw [Nat.card_Icc]
  omega

lemma comparable_index_sum_le (k : ℕ) :
    (∑ i ∈ Finset.Icc (k - 5) k, 2 * t i ^ 2) ≤ 12 * t k ^ 2 := by
  apply comparable_use_le (comparable_indices_card_le k)
  intro i hi
  exact (Finset.mem_Icc.mp hi).2

/-- The physical-bank bound for arbitrary subfamilies of the six comparable
ledgers and of the sufficiently lower far bins. -/
lemma total_bank_use_finite {near far : Finset ℕ} {k : ℕ}
    (hc : near.card ≤ 6) (hn : ∀ i ∈ near, i ≤ k)
    (hf : ∀ i ∈ far, i + 6 ≤ k) :
    (∑ i ∈ near, 2 * t i ^ 2) + (∑ i ∈ far, D i ^ 2) ≤ R k := by
  have hn' := comparable_use_le hc hn
  by_cases hk : 6 ≤ k
  · have hf' : (∑ i ∈ far, D i ^ 2) ≤ 2 * D (k - 6) ^ 2 := by
      apply sum_D_sq_subset_le
      intro i hi
      have := hf i hi
      omega
    have hb := total_bank_use_le_R hk
    omega
  · have he : far = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro i hi
      have := hf i hi
      omega)
    rw [he, Finset.sum_empty, Nat.add_zero]
    have hb := comparable_twice_use_le_R k
    omega

/-- A fixed hundred CFS contractions reduce the comparable-bin exponent to
at most `1/1024`; this is exact rational arithmetic, independent of any graph. -/
lemma cfs_hundred_rounds : (32 : ℚ) * (9 / 10 : ℚ) ^ 100 ≤ 1 / 1024 := by
  norm_num

end OwnedBankScales
