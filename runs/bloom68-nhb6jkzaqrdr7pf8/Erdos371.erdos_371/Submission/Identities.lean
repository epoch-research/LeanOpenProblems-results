import Submission.Basic

/-!
# Algebraic, Telescoping, and Idempotence Identities for Erdős Problem 371

This module proves:
1. Basic algebraic identities for `smoothInd` (`u_y`) and `bandInd` (`θ_{y,z}`),
2. All-integer idempotence of `P`, `smoothInd`, and `bandInd` under multiplication by $y$-smooth integers,
3. Pointwise Adjacent-Band Decomposition of `delta n` across any partition $y_0 \le y_1 \le \dots \le y_K$,
4. Opposite-Sides Telescoping bounds on any interval $[a, b)$,
5. Coprime divisor-pair uniqueness on intervals of length $\le d e$.
-/

open Filter Topology BigOperators Set

namespace Erdos371

lemma smoothInd_eq_one {y : ℝ} {n : ℕ} (hn : n ≠ 0) (hP : (P n : ℝ) ≤ y) :
    smoothInd y n = 1 := by
  unfold smoothInd
  rw [if_neg hn, if_pos hP]

lemma smoothInd_eq_zero_of_gt {y : ℝ} {n : ℕ} (hP : y < (P n : ℝ)) :
    smoothInd y n = 0 := by
  unfold smoothInd
  split_ifs with hn hle
  · rfl
  · exact absurd hle (not_le_of_gt hP)
  · rfl

@[simp]
lemma smoothInd_zero (y : ℝ) : smoothInd y 0 = 0 := by
  unfold smoothInd
  simp

@[simp]
lemma bandInd_zero (y z : ℝ) : bandInd y z 0 = 0 := by
  unfold bandInd
  simp

lemma smoothInd_nonneg (y : ℝ) (n : ℕ) : 0 ≤ smoothInd y n := by
  unfold smoothInd
  split_ifs <;> norm_num

lemma smoothInd_le_one (y : ℝ) (n : ℕ) : smoothInd y n ≤ 1 := by
  unfold smoothInd
  split_ifs <;> norm_num

lemma abs_smoothInd_le_one (y : ℝ) (n : ℕ) : |smoothInd y n| ≤ 1 := by
  unfold smoothInd
  split_ifs <;> norm_num

lemma bandInd_nonneg (y z : ℝ) (n : ℕ) : 0 ≤ bandInd y z n := by
  unfold bandInd
  split_ifs <;> norm_num

lemma bandInd_le_one (y z : ℝ) (n : ℕ) : bandInd y z n ≤ 1 := by
  unfold bandInd
  split_ifs <;> norm_num

lemma abs_bandInd_le_one (y z : ℝ) (n : ℕ) : |bandInd y z n| ≤ 1 := by
  unfold bandInd
  split_ifs <;> norm_num

/-- For `y ≤ z`, `bandInd y z n = smoothInd z n - smoothInd y n`. -/
lemma bandInd_eq_sub (y z : ℝ) (hyz : y ≤ z) (n : ℕ) :
    bandInd y z n = smoothInd z n - smoothInd y n := by
  unfold bandInd smoothInd
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [if_neg hn, if_neg hn, if_neg hn]
    by_cases hy : (P n : ℝ) ≤ y
    · have hz : (P n : ℝ) ≤ z := hy.trans hyz
      have hband : ¬(y < (P n : ℝ) ∧ (P n : ℝ) ≤ z) := fun h => not_lt_of_ge hy h.1
      rw [if_neg hband, if_pos hz, if_pos hy, sub_self]
    · by_cases hz : (P n : ℝ) ≤ z
      · have hband : y < (P n : ℝ) ∧ (P n : ℝ) ≤ z := ⟨not_le.mp hy, hz⟩
        rw [if_pos hband, if_pos hz, if_neg hy, sub_zero]
      · have hband : ¬(y < (P n : ℝ) ∧ (P n : ℝ) ≤ z) := fun h => hz h.2
        rw [if_neg hband, if_neg hz, if_neg hy, sub_zero]

lemma smoothInd_add_bandInd (y z : ℝ) (hyz : y ≤ z) (n : ℕ) :
    smoothInd y n + bandInd y z n = smoothInd z n := by
  rw [bandInd_eq_sub y z hyz n]
  ring

/-- `P (a * b) = max (P a) (P b)` for all positive integers `a, b`. -/
lemma P_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    P (a * b) = max (P a) (P b) :=
  Nat.maxPrimeFac_mul ha hb

lemma P_le_self (n : ℕ) : P n ≤ n := Nat.maxPrimeFac_le

/-- All-integer idempotence for `smoothInd`: multiplying by any positive `d` with `P d ≤ y`
leaves `smoothInd y k` unchanged for ALL `k`. -/
lemma smoothInd_mul_of_P_le {y : ℝ} {d : ℕ} (hd : d ≠ 0) (hPd : (P d : ℝ) ≤ y) (k : ℕ) :
    smoothInd y (d * k) = smoothInd y k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hdk : d * k ≠ 0 := mul_ne_zero hd hk
    unfold smoothInd
    rw [if_neg hdk, if_neg hk, P_mul hd hk]
    push_cast
    have hmax : max (P d : ℝ) (P k : ℝ) ≤ y ↔ (P k : ℝ) ≤ y :=
      ⟨fun h => (le_max_right _ _).trans h, fun h => max_le hPd h⟩
    by_cases hkP : (P k : ℝ) ≤ y
    · rw [if_pos (hmax.mpr hkP), if_pos hkP]
    · rw [if_neg (mt hmax.mp hkP), if_neg hkP]

/-- All-integer idempotence for `bandInd`: multiplying by any positive `d` with `P d ≤ y`
leaves `bandInd y z k` unchanged for ALL `k` when `y ≤ z`. -/
lemma bandInd_mul_of_P_le {y z : ℝ} (hyz : y ≤ z) {d : ℕ} (hd : d ≠ 0)
    (hPd : (P d : ℝ) ≤ y) (k : ℕ) :
    bandInd y z (d * k) = bandInd y z k := by
  rw [bandInd_eq_sub y z hyz (d * k), bandInd_eq_sub y z hyz k,
    smoothInd_mul_of_P_le hd hPd k, smoothInd_mul_of_P_le hd (hPd.trans hyz) k]

/-- If `P a < P b`, then `bandInd y z a * smoothInd y b = 0`. -/
lemma bandInd_mul_smoothInd_of_lt (y z : ℝ) {a b : ℕ} (hlt : P a < P b) :
    bandInd y z a * smoothInd y b = 0 := by
  by_cases hby : (P b : ℝ) ≤ y
  · have ha_not : ¬(y < (P a : ℝ) ∧ (P a : ℝ) ≤ z) := by
      rintro ⟨h1, _⟩
      have hlt_real : (P a : ℝ) < (P b : ℝ) := Nat.cast_lt.mpr hlt
      linarith
    have ha0 : bandInd y z a = 0 := by
      unfold bandInd
      rw [if_neg ha_not, ite_self]
    rw [ha0, zero_mul]
  · have hb0 : smoothInd y b = 0 := smoothInd_eq_zero_of_gt (not_le.mp hby)
    rw [hb0, mul_zero]

/-- If `a ≠ 0` and `P a < P b`, then `smoothInd z a * bandInd y z b = bandInd y z b`. -/
lemma smoothInd_mul_bandInd_of_lt (y z : ℝ) {a b : ℕ} (ha : a ≠ 0) (hlt : P a < P b) :
    smoothInd z a * bandInd y z b = bandInd y z b := by
  by_cases hbz : (P b : ℝ) ≤ z
  · have haz : (P a : ℝ) ≤ z := (Nat.cast_lt.mpr hlt).le.trans hbz
    rw [smoothInd_eq_one ha haz, one_mul]
  · have hb_not : ¬(y < (P b : ℝ) ∧ (P b : ℝ) ≤ z) := fun h => hbz h.2
    have hb0 : bandInd y z b = 0 := by
      unfold bandInd
      rw [if_neg hb_not, ite_self]
    rw [hb0, mul_zero]

/-- Single-band step identity when `P n < P (n + 1)` and `y ≤ z`. -/
lemma band_step_of_lt {y z : ℝ} (hyz : y ≤ z) {n : ℕ} (hn : 1 ≤ n) (hlt : P n < P (n + 1)) :
    smoothInd y n * bandInd y z (n + 1) - bandInd y z n * smoothInd y (n + 1) +
      bandInd y z n * bandInd y z (n + 1) * delta n =
      bandInd y z (n + 1) := by
  have hn0 : n ≠ 0 := by omega
  have h1 : smoothInd y n * bandInd y z (n + 1) - bandInd y z n * smoothInd y (n + 1) +
      bandInd y z n * bandInd y z (n + 1) * delta n =
      (smoothInd y n + bandInd y z n) * bandInd y z (n + 1) -
        bandInd y z n * smoothInd y (n + 1) := by
    rw [delta_of_lt hlt]
    ring
  rw [h1, smoothInd_add_bandInd y z hyz n,
    smoothInd_mul_bandInd_of_lt y z hn0 hlt,
    bandInd_mul_smoothInd_of_lt y z hlt, sub_zero]

/-- Single-band step identity when `P (n + 1) < P n` and `y ≤ z`. -/
lemma band_step_of_gt {y z : ℝ} (hyz : y ≤ z) {n : ℕ} (_hn : 1 ≤ n) (hgt : P (n + 1) < P n) :
    smoothInd y n * bandInd y z (n + 1) - bandInd y z n * smoothInd y (n + 1) +
      bandInd y z n * bandInd y z (n + 1) * delta n =
      -bandInd y z n := by
  have hn1 : n + 1 ≠ 0 := by omega
  have h1 : smoothInd y n * bandInd y z (n + 1) - bandInd y z n * smoothInd y (n + 1) +
      bandInd y z n * bandInd y z (n + 1) * delta n =
      smoothInd y n * bandInd y z (n + 1) -
        (smoothInd y (n + 1) + bandInd y z (n + 1)) * bandInd y z n := by
    rw [delta_of_gt hgt]
    ring
  have hcomm : smoothInd y n * bandInd y z (n + 1) = bandInd y z (n + 1) * smoothInd y n :=
    mul_comm _ _
  rw [h1, hcomm, bandInd_mul_smoothInd_of_lt y z hgt,
    smoothInd_add_bandInd y z hyz (n + 1),
    smoothInd_mul_bandInd_of_lt y z hn1 hgt, zero_sub]

/-- Pointwise Adjacent-Band Decomposition of `delta n` across any monotone partition
`y 0 ≤ y 1 ≤ ... ≤ y K` with `y 0 < 1` and `max (P n) (P (n + 1)) ≤ y K`. -/
theorem delta_eq_sum_band (K : ℕ) (y : ℕ → ℝ)
    (hmono : ∀ k < K, y k ≤ y (k + 1))
    {n : ℕ} (hn : 1 ≤ n) (hy0 : y 0 < 1)
    (hyK_n : (P n : ℝ) ≤ y K) (hyK_n1 : (P (n + 1) : ℝ) ≤ y K) :
    delta n =
      (∑ k ∈ Finset.range K,
        (smoothInd (y k) n * bandInd (y k) (y (k + 1)) (n + 1) -
          bandInd (y k) (y (k + 1)) n * smoothInd (y k) (n + 1))) +
      (∑ k ∈ Finset.range K,
        bandInd (y k) (y (k + 1)) n * bandInd (y k) (y (k + 1)) (n + 1) * delta n) := by
  rw [← Finset.sum_add_distrib]
  have hn0 : n ≠ 0 := by omega
  have hn1 : n + 1 ≠ 0 := by omega
  have hu0_n : smoothInd (y 0) n = 0 := by
    apply smoothInd_eq_zero_of_gt
    have : (1 : ℝ) ≤ (P n : ℝ) := Nat.one_le_cast.mpr (one_le_P hn)
    linarith
  have hu0_n1 : smoothInd (y 0) (n + 1) = 0 := by
    apply smoothInd_eq_zero_of_gt
    have : (1 : ℝ) ≤ (P (n + 1) : ℝ) := Nat.one_le_cast.mpr (one_le_P (by omega))
    linarith
  have huK_n : smoothInd (y K) n = 1 := smoothInd_eq_one hn0 hyK_n
  have huK_n1 : smoothInd (y K) (n + 1) = 1 := smoothInd_eq_one hn1 hyK_n1
  rcases lt_or_gt_of_ne (P_ne_P_succ hn) with hlt | hgt
  · have h_sum : ∑ k ∈ Finset.range K,
        (smoothInd (y k) n * bandInd (y k) (y (k + 1)) (n + 1) -
          bandInd (y k) (y (k + 1)) n * smoothInd (y k) (n + 1) +
          bandInd (y k) (y (k + 1)) n * bandInd (y k) (y (k + 1)) (n + 1) * delta n) =
        ∑ k ∈ Finset.range K, (smoothInd (y (k + 1)) (n + 1) - smoothInd (y k) (n + 1)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [band_step_of_lt (hmono k hk) hn hlt, bandInd_eq_sub (y k) (y (k + 1)) (hmono k hk)]
    rw [h_sum, Finset.sum_range_sub (fun k => smoothInd (y k) (n + 1)) K,
      huK_n1, hu0_n1, sub_zero, delta_of_lt hlt]
  · have h_sum : ∑ k ∈ Finset.range K,
        (smoothInd (y k) n * bandInd (y k) (y (k + 1)) (n + 1) -
          bandInd (y k) (y (k + 1)) n * smoothInd (y k) (n + 1) +
          bandInd (y k) (y (k + 1)) n * bandInd (y k) (y (k + 1)) (n + 1) * delta n) =
        ∑ k ∈ Finset.range K, -(smoothInd (y (k + 1)) n - smoothInd (y k) n) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [band_step_of_gt (hmono k hk) hn hgt, bandInd_eq_sub (y k) (y (k + 1)) (hmono k hk)]
    rw [h_sum, Finset.sum_neg_distrib, Finset.sum_range_sub (fun k => smoothInd (y k) n) K,
      huK_n, hu0_n, sub_zero, delta_of_gt hgt]

/-- Interval-sum Adjacent-Band Decomposition of `∑_{n ∈ Ico 1 X} delta n`. -/
theorem sum_delta_eq_sum_band (X K : ℕ) (y : ℕ → ℝ)
    (hmono : ∀ k < K, y k ≤ y (k + 1))
    (hy0 : y 0 < 1) (hyK : (X : ℝ) ≤ y K) :
    ∑ n ∈ Finset.Ico 1 X, delta n =
      (∑ k ∈ Finset.range K, ∑ n ∈ Finset.Ico 1 X,
        (smoothInd (y k) n * bandInd (y k) (y (k + 1)) (n + 1) -
          bandInd (y k) (y (k + 1)) n * smoothInd (y k) (n + 1))) +
      (∑ k ∈ Finset.range K, ∑ n ∈ Finset.Ico 1 X,
        bandInd (y k) (y (k + 1)) n * bandInd (y k) (y (k + 1)) (n + 1) * delta n) := by
  have h_pt : ∑ n ∈ Finset.Ico 1 X, delta n =
      ∑ n ∈ Finset.Ico 1 X,
        ((∑ k ∈ Finset.range K,
          (smoothInd (y k) n * bandInd (y k) (y (k + 1)) (n + 1) -
            bandInd (y k) (y (k + 1)) n * smoothInd (y k) (n + 1))) +
        (∑ k ∈ Finset.range K,
          bandInd (y k) (y (k + 1)) n * bandInd (y k) (y (k + 1)) (n + 1) * delta n)) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Ico] at hn
    have hPn : (P n : ℝ) ≤ y K := by
      have : P n ≤ X := (P_le_self n).trans (le_of_lt hn.2)
      exact (Nat.cast_le.mpr this).trans hyK
    have hPn1 : (P (n + 1) : ℝ) ≤ y K := by
      have : P (n + 1) ≤ X := (P_le_self (n + 1)).trans hn.2
      exact (Nat.cast_le.mpr this).trans hyK
    exact delta_eq_sum_band K y hmono hn.1 hy0 hPn hPn1
  rw [h_pt, Finset.sum_add_distrib]
  congr 1 <;> exact Finset.sum_comm

/-- Triangle inequality bound for `|∑_{n ∈ Ico 1 X} delta n|` across bands. -/
theorem abs_sum_delta_le_sum_band (X K : ℕ) (y : ℕ → ℝ)
    (hmono : ∀ k < K, y k ≤ y (k + 1))
    (hy0 : y 0 < 1) (hyK : (X : ℝ) ≤ y K) :
    |∑ n ∈ Finset.Ico 1 X, delta n| ≤
      (∑ k ∈ Finset.range K, |∑ n ∈ Finset.Ico 1 X,
        (smoothInd (y k) n * bandInd (y k) (y (k + 1)) (n + 1) -
          bandInd (y k) (y (k + 1)) n * smoothInd (y k) (n + 1))|) +
      (∑ k ∈ Finset.range K, ∑ n ∈ Finset.Ico 1 X,
        bandInd (y k) (y (k + 1)) n * bandInd (y k) (y (k + 1)) (n + 1)) := by
  rw [sum_delta_eq_sum_band X K y hmono hy0 hyK]
  refine (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (bandInd_nonneg _ _ _),
    abs_of_nonneg (bandInd_nonneg _ _ _)]
  have h_nonneg : 0 ≤ bandInd (y k) (y (k + 1)) n * bandInd (y k) (y (k + 1)) (n + 1) :=
    mul_nonneg (bandInd_nonneg _ _ _) (bandInd_nonneg _ _ _)
  exact mul_le_of_le_one_right h_nonneg (abs_delta_le_one n)

/-- Telescoping sum of `f n - f (n + 1)` over `Finset.Ico a b` when `a ≤ b`. -/
lemma sum_Ico_sub (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (f n - f (n + 1)) = f a - f b := by
  rw [Finset.sum_Ico_eq_sum_range]
  have h1 : ∑ x ∈ Finset.range (b - a), (f (a + x) - f (a + x + 1)) =
      ∑ x ∈ Finset.range (b - a), (f (a + x) - f (a + (x + 1))) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Nat.add_assoc]
  rw [h1, Finset.sum_range_sub' (fun x => f (a + x)) (b - a),
    Nat.add_zero, Nat.add_sub_of_le hab]

/-- Opposite-sides telescoping bound: for any function `f : ℕ → ℝ` with `0 ≤ f n ≤ 1`,
`|∑_{n ∈ Ico a b} (f n - f (n + 1))| ≤ 1`. -/
lemma abs_sum_Ico_sub_le_one (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1)
    (a b : ℕ) :
    |∑ n ∈ Finset.Ico a b, (f n - f (n + 1))| ≤ 1 := by
  rcases le_or_gt a b with hab | hab
  · rw [sum_Ico_sub f hab, abs_le]
    constructor <;> linarith [hf0 a, hf1 a, hf0 b, hf1 b]
  · rw [Finset.Ico_eq_empty_of_le (le_of_lt hab), Finset.sum_empty, abs_zero]
    norm_num

/-- Coprime divisor-pair uniqueness on short intervals: if `gcd d e = 1` and `n₁ ≤ n₂ < n₁ + d * e`
both satisfy `d ∣ nᵢ` and `e ∣ (nᵢ + 1)`, then `n₁ = n₂`. -/
lemma eq_of_dvd_of_dvd_succ_of_lt {d e n₁ n₂ : ℕ} (hcop : Nat.Coprime d e)
    (hle : n₁ ≤ n₂) (hlt : n₂ < n₁ + d * e)
    (hd1 : d ∣ n₁) (he1 : e ∣ (n₁ + 1)) (hd2 : d ∣ n₂) (he2 : e ∣ (n₂ + 1)) :
    n₁ = n₂ := by
  have hd_diff : d ∣ (n₂ - n₁) := Nat.dvd_sub hd2 hd1
  have he_diff : e ∣ (n₂ - n₁) := by
    have hsub : (n₂ + 1) - (n₁ + 1) = n₂ - n₁ := Nat.succ_sub_succ n₂ n₁
    rw [← hsub]
    exact Nat.dvd_sub he2 he1
  have hde_diff : d * e ∣ (n₂ - n₁) := hcop.mul_dvd_of_dvd_of_dvd hd_diff he_diff
  rcases eq_or_lt_of_le hle with h_eq | h_strict
  · exact h_eq
  · exfalso
    have hpos : 0 < n₂ - n₁ := Nat.sub_pos_of_lt h_strict
    have hge : d * e ≤ n₂ - n₁ := Nat.le_of_dvd hpos hde_diff
    omega

/-- Upper bound on `{n ∈ Ico 1 X : d ∣ n ∧ e ∣ (n + 1)}.card` for coprime `d, e ≥ 1`. -/
theorem card_dvd_dvd_succ_le (X : ℕ) {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (hcop : Nat.Coprime d e) :
    ((Finset.Ico 1 X).filter (fun n => d ∣ n ∧ e ∣ (n + 1))).card ≤ X / (d * e) + 1 := by
  have hM : 0 < d * e := Nat.mul_pos hd he
  have hinj : Set.InjOn (fun n => n / (d * e))
      ↑((Finset.Ico 1 X).filter (fun n => d ∣ n ∧ e ∣ (n + 1))) := by
    intro n₁ hn₁ n₂ hn₂ hdiv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂
    have hmul : (d * e) * (n₁ / (d * e)) = (d * e) * (n₂ / (d * e)) :=
      congrArg ((d * e) * ·) hdiv
    have h1 := Nat.div_add_mod n₁ (d * e)
    have h2 := Nat.div_add_mod n₂ (d * e)
    rcases le_total n₁ n₂ with hle | hle
    · apply eq_of_dvd_of_dvd_succ_of_lt hcop hle _ hn₁.2.1 hn₁.2.2 hn₂.2.1 hn₂.2.2
      have hmod2 : n₂ % (d * e) < d * e := Nat.mod_lt n₂ hM
      omega
    · symm
      apply eq_of_dvd_of_dvd_succ_of_lt hcop hle _ hn₂.2.1 hn₂.2.2 hn₁.2.1 hn₁.2.2
      have hmod1 : n₁ % (d * e) < d * e := Nat.mod_lt n₁ hM
      omega
  have hmaps : Set.MapsTo (fun n => n / (d * e))
      ↑((Finset.Ico 1 X).filter (fun n => d ∣ n ∧ e ∣ (n + 1)))
      ↑(Finset.range (X / (d * e) + 1)) := by
    intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hn ⊢
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt hn.1.2))
  simpa using Finset.card_le_card_of_injOn (fun n => n / (d * e)) hmaps hinj

/-- Existence of a solution `r ∈ [1, d * e]` to `d ∣ r ∧ e ∣ (r + 1)` for coprime `d, e ≥ 1`. -/
lemma exists_dvd_dvd_succ_Icc {d e : ℕ} (hd : 0 < d) (he : 0 < e) (hcop : Nat.Coprime d e) :
    ∃ r, 1 ≤ r ∧ r ≤ d * e ∧ d ∣ r ∧ e ∣ (r + 1) := by
  have hM : 0 < d * e := Nat.mul_pos hd he
  let c := Nat.chineseRemainder hcop 0 (e - 1)
  have hc_d : d ∣ c.val := by
    have h1 : c.val ≡ 0 [MOD d] := c.prop.1
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h1)
  have hc_e : e ∣ (c.val + 1) := by
    have h1 : c.val + 1 ≡ (e - 1) + 1 [MOD e] := c.prop.2.add_right 1
    rw [Nat.sub_add_cancel he] at h1
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h1)
  let r0 := c.val % (d * e)
  have hr0_lt : r0 < d * e := Nat.mod_lt c.val hM
  have hr0_d : d ∣ r0 :=
    (Nat.dvd_mod_iff (dvd_mul_right d e)).mpr hc_d
  have hr0_e : e ∣ (r0 + 1) := by
    have hmod : c.val + 1 = (d * e) * (c.val / (d * e)) + (r0 + 1) := by
      have := Nat.div_add_mod c.val (d * e)
      omega
    have he_mul : e ∣ (d * e) * (c.val / (d * e)) :=
      dvd_mul_of_dvd_left (dvd_mul_left e d) _
    exact (Nat.dvd_add_right he_mul).mp (hmod ▸ hc_e)
  rcases eq_or_ne r0 0 with hr0 | hr0
  · refine ⟨d * e, hM, le_rfl, dvd_mul_right d e, ?_⟩
    rw [hr0, zero_add] at hr0_e
    exact dvd_add (dvd_mul_left e d) hr0_e
  · exact ⟨r0, Nat.pos_of_ne_zero hr0, le_of_lt hr0_lt, hr0_d, hr0_e⟩

/-- Lower bound on `{n ∈ Ico 1 X : d ∣ n ∧ e ∣ (n + 1)}.card` for coprime `d, e ≥ 1`. -/
theorem le_card_dvd_dvd_succ (X : ℕ) {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (hcop : Nat.Coprime d e) :
    (X - 1) / (d * e) ≤ ((Finset.Ico 1 X).filter (fun n => d ∣ n ∧ e ∣ (n + 1))).card := by
  have hM : 0 < d * e := Nat.mul_pos hd he
  rcases exists_dvd_dvd_succ_Icc hd he hcop with ⟨r, hr1, hrM, hrd, hre⟩
  let f := fun q => q * (d * e) + r
  have hinj : Set.InjOn f ↑(Finset.range ((X - 1) / (d * e))) := by
    intro q₁ _ q₂ _ hfq
    dsimp only [f] at hfq
    have hmul : q₁ * (d * e) = q₂ * (d * e) := by omega
    exact Nat.eq_of_mul_eq_mul_right hM hmul
  have hmaps : Set.MapsTo f ↑(Finset.range ((X - 1) / (d * e)))
      ↑((Finset.Ico 1 X).filter (fun n => d ∣ n ∧ e ∣ (n + 1))) := by
    intro q hq
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico] at hq ⊢
    dsimp only [f]
    have hq_le : (q + 1) * (d * e) ≤ ((X - 1) / (d * e)) * (d * e) :=
      Nat.mul_le_mul_right (d * e) hq
    have hdiv_le : ((X - 1) / (d * e)) * (d * e) ≤ X - 1 :=
      Nat.div_mul_le_self (X - 1) (d * e)
    have hq_exp : (q + 1) * (d * e) = q * (d * e) + d * e :=
      Nat.add_one_mul q (d * e)
    have hX_pos : 1 ≤ X := by
      have : 0 < (X - 1) / (d * e) := lt_of_le_of_lt (Nat.zero_le q) hq
      have : 0 < X - 1 := Nat.pos_of_div_pos this
      omega
    refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
    · exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right d e) q) hrd
    · rw [show q * (d * e) + r + 1 = q * (d * e) + (r + 1) by omega]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_left e d) q) hre
  simpa using Finset.card_le_card_of_injOn f hmaps hinj

/-- Antisymmetric Divisor-Sum Cancellation Lemma: for all coprime `d, e ≥ 1` and all `X`,
the main term `X / (d * e)` cancels identically between `(d ∣ n ∧ e ∣ (n + 1))` and
`(e ∣ n ∧ d ∣ (n + 1))`, leaving a discrepancy of at most `2`. -/
theorem abs_card_dvd_dvd_succ_sub_le (X : ℕ) {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (hcop : Nat.Coprime d e) :
    |(((Finset.Ico 1 X).filter (fun n => d ∣ n ∧ e ∣ (n + 1))).card : ℝ) -
      (((Finset.Ico 1 X).filter (fun n => e ∣ n ∧ d ∣ (n + 1))).card : ℝ)| ≤ 2 := by
  have h1_ub : (((Finset.Ico 1 X).filter (fun n => d ∣ n ∧ e ∣ (n + 1))).card : ℝ) ≤
      ((X / (d * e) : ℕ) : ℝ) + 1 := by
    exact_mod_cast card_dvd_dvd_succ_le X hd he hcop
  have h1_lb : (((X - 1) / (d * e) : ℕ) : ℝ) ≤
      (((Finset.Ico 1 X).filter (fun n => d ∣ n ∧ e ∣ (n + 1))).card : ℝ) := by
    exact_mod_cast le_card_dvd_dvd_succ X hd he hcop
  have h2_ub : (((Finset.Ico 1 X).filter (fun n => e ∣ n ∧ d ∣ (n + 1))).card : ℝ) ≤
      ((X / (d * e) : ℕ) : ℝ) + 1 := by
    rw [Nat.mul_comm d e]
    exact_mod_cast card_dvd_dvd_succ_le X he hd hcop.symm
  have h2_lb : (((X - 1) / (d * e) : ℕ) : ℝ) ≤
      (((Finset.Ico 1 X).filter (fun n => e ∣ n ∧ d ∣ (n + 1))).card : ℝ) := by
    rw [Nat.mul_comm d e]
    exact_mod_cast le_card_dvd_dvd_succ X he hd hcop.symm
  have h_div_diff : ((X / (d * e) : ℕ) : ℝ) ≤ (((X - 1) / (d * e) : ℕ) : ℝ) + 1 := by
    have hnat : X / (d * e) ≤ (X - 1) / (d * e) + 1 := by
      rcases eq_or_ne X 0 with rfl | hX
      · simp
      · have hle : X ≤ (X - 1) + (d * e) := by
          have : 1 ≤ d * e := Nat.mul_pos hd he
          omega
        calc
          X / (d * e) ≤ ((X - 1) + (d * e)) / (d * e) := Nat.div_le_div_right hle
          _ = (X - 1) / (d * e) + 1 := Nat.add_div_right (X - 1) (Nat.mul_pos hd he)
    exact_mod_cast hnat
  rw [abs_le]
  constructor <;> linarith

end Erdos371
