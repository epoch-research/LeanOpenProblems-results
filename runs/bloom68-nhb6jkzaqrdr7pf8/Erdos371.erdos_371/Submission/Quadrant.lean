import Submission.Stopping

/-!
# Quadrant Splitting and Cofactor Order Reversal for Erdős Problem 371

This module proves:
1. Pointwise Quadrant Splitting of `delta n` at any threshold `y`:
   `delta n = u_y(n) u_y(n+1) delta n + (1 - u_y(n))(1 - u_y(n+1)) delta n + (u_y(n) - u_y(n+1))`,
   which eliminates the cross-quadrant identically up to a telescoping term bounded by `1`.
2. Interval Quadrant Splitting separating `P n, P (n + 1) ≤ Y₁` (Lower Quadrant) from
   `P n, P (n + 1) > Y₂` (Upper Quadrant) up to the narrow band `(Y₁, Y₂]`.
3. Cofactor Order Reversal in the Upper Quadrant: whenever `P n > n / P n` and `P (n + 1) > (n + 1) / P (n + 1)`,
   `P n < P (n + 1) ↔ (n + 1) / P (n + 1) < n / P n`.
-/

open Filter Topology BigOperators Set

namespace Erdos371

/-- Roughness indicator `1_{P n > y}` for `n ≥ 1` (and `0` at `n = 0`). -/
noncomputable def roughInd (y : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else 1 - smoothInd y n

lemma roughInd_nonneg (y : ℝ) (n : ℕ) : 0 ≤ roughInd y n := by
  unfold roughInd
  split_ifs
  · norm_num
  · linarith [smoothInd_le_one y n]

lemma roughInd_le_one (y : ℝ) (n : ℕ) : roughInd y n ≤ 1 := by
  unfold roughInd
  split_ifs
  · norm_num
  · linarith [smoothInd_nonneg y n]

lemma smoothInd_add_roughInd (y : ℝ) {n : ℕ} (hn : n ≠ 0) :
    smoothInd y n + roughInd y n = 1 := by
  unfold roughInd
  rw [if_neg hn]
  ring

lemma roughInd_sub_roughInd (y z : ℝ) (hyz : y ≤ z) (n : ℕ) :
    roughInd y n - roughInd z n = bandInd y z n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [roughInd]
  · unfold roughInd
    rw [if_neg hn, if_neg hn, bandInd_eq_sub y z hyz n]
    ring

/-- Pointwise Quadrant Splitting identity at any threshold `y`:
for every `n ≥ 1`, the cross terms between `smoothInd y` and `roughInd y` equal `smoothInd y n - smoothInd y (n + 1)`. -/
theorem delta_quadrant_split (y : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    delta n =
      smoothInd y n * smoothInd y (n + 1) * delta n +
      roughInd y n * roughInd y (n + 1) * delta n +
      (smoothInd y n - smoothInd y (n + 1)) := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n + 1 ≠ 0 := by omega
  unfold roughInd
  rw [if_neg hn0, if_neg hn1]
  by_cases h1 : (P n : ℝ) ≤ y
  · by_cases h2 : (P (n + 1) : ℝ) ≤ y
    · rw [smoothInd_eq_one hn0 h1, smoothInd_eq_one hn1 h2]
      ring
    · have hlt : P n < P (n + 1) :=
        Nat.cast_lt.mp (lt_of_le_of_lt h1 (not_le.mp h2))
      rw [smoothInd_eq_one hn0 h1, smoothInd_eq_zero_of_gt (not_le.mp h2), delta_of_lt hlt]
      ring
  · by_cases h2 : (P (n + 1) : ℝ) ≤ y
    · have hgt : P (n + 1) < P n :=
        Nat.cast_lt.mp (lt_of_le_of_lt h2 (not_le.mp h1))
      rw [smoothInd_eq_zero_of_gt (not_le.mp h1), smoothInd_eq_one hn1 h2, delta_of_gt hgt]
      ring
    · rw [smoothInd_eq_zero_of_gt (not_le.mp h1), smoothInd_eq_zero_of_gt (not_le.mp h2)]
      ring

/-- Interval Quadrant Splitting bound separating the Lower Quadrant (`P ≤ y`) and Upper Quadrant (`P > z`)
for any `y ≤ z`, with cross-quadrant error at most `1` and narrow-band error at most `2 ∑ bandInd y z`. -/
theorem abs_sum_delta_le_quadrant_split (X : ℕ) (y z : ℝ) (hyz : y ≤ z) :
    |∑ n ∈ Finset.Ico 1 X, delta n| ≤
      |∑ n ∈ Finset.Ico 1 X, smoothInd y n * smoothInd y (n + 1) * delta n| +
      |∑ n ∈ Finset.Ico 1 X, roughInd z n * roughInd z (n + 1) * delta n| +
      (∑ n ∈ Finset.Ico 1 X, (bandInd y z n + bandInd y z (n + 1))) + 1 := by
  have h_id : ∑ n ∈ Finset.Ico 1 X, delta n =
      (∑ n ∈ Finset.Ico 1 X, smoothInd y n * smoothInd y (n + 1) * delta n) +
      (∑ n ∈ Finset.Ico 1 X, roughInd z n * roughInd z (n + 1) * delta n) +
      (∑ n ∈ Finset.Ico 1 X,
        (roughInd y n * roughInd y (n + 1) - roughInd z n * roughInd z (n + 1)) * delta n) +
      (∑ n ∈ Finset.Ico 1 X, (smoothInd y n - smoothInd y (n + 1))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Ico] at hn
    conv_lhs => rw [delta_quadrant_split y hn.1]
    ring
  have h_tel : |∑ n ∈ Finset.Ico 1 X, (smoothInd y n - smoothInd y (n + 1))| ≤ 1 :=
    abs_sum_Ico_sub_le_one (smoothInd y) (smoothInd_nonneg y) (smoothInd_le_one y) 1 X
  have h_mid : |∑ n ∈ Finset.Ico 1 X,
      (roughInd y n * roughInd y (n + 1) - roughInd z n * roughInd z (n + 1)) * delta n| ≤
      ∑ n ∈ Finset.Ico 1 X, (bandInd y z n + bandInd y z (n + 1)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    have h_decomp : roughInd y n * roughInd y (n + 1) - roughInd z n * roughInd z (n + 1) =
        bandInd y z n * roughInd y (n + 1) + roughInd z n * bandInd y z (n + 1) := by
      rw [← roughInd_sub_roughInd y z hyz n, ← roughInd_sub_roughInd y z hyz (n + 1)]
      ring
    have h_nonneg : 0 ≤ roughInd y n * roughInd y (n + 1) - roughInd z n * roughInd z (n + 1) := by
      rw [h_decomp]
      exact add_nonneg (mul_nonneg (bandInd_nonneg _ _ _) (roughInd_nonneg _ _))
        (mul_nonneg (roughInd_nonneg _ _) (bandInd_nonneg _ _ _))
    have h_le : roughInd y n * roughInd y (n + 1) - roughInd z n * roughInd z (n + 1) ≤
        bandInd y z n + bandInd y z (n + 1) := by
      rw [h_decomp]
      exact add_le_add
        (mul_le_of_le_one_right (bandInd_nonneg _ _ _) (roughInd_le_one _ _))
        (mul_le_of_le_one_left (bandInd_nonneg _ _ _) (roughInd_le_one _ _))
    rw [abs_mul, abs_of_nonneg h_nonneg]
    exact (mul_le_of_le_one_right h_nonneg (abs_delta_le_one n)).trans h_le
  rw [h_id]
  have h1 := abs_add_le
    ((∑ n ∈ Finset.Ico 1 X, smoothInd y n * smoothInd y (n + 1) * delta n) +
      (∑ n ∈ Finset.Ico 1 X, roughInd z n * roughInd z (n + 1) * delta n) +
      (∑ n ∈ Finset.Ico 1 X,
        (roughInd y n * roughInd y (n + 1) - roughInd z n * roughInd z (n + 1)) * delta n))
    (∑ n ∈ Finset.Ico 1 X, (smoothInd y n - smoothInd y (n + 1)))
  have h2 := abs_add_le
    ((∑ n ∈ Finset.Ico 1 X, smoothInd y n * smoothInd y (n + 1) * delta n) +
      (∑ n ∈ Finset.Ico 1 X, roughInd z n * roughInd z (n + 1) * delta n))
    (∑ n ∈ Finset.Ico 1 X,
      (roughInd y n * roughInd y (n + 1) - roughInd z n * roughInd z (n + 1)) * delta n)
  have h3 := abs_add_le
    (∑ n ∈ Finset.Ico 1 X, smoothInd y n * smoothInd y (n + 1) * delta n)
    (∑ n ∈ Finset.Ico 1 X, roughInd z n * roughInd z (n + 1) * delta n)
  linarith

/-- Cofactor `m(n) = n / P n`. -/
noncomputable def cofactor (n : ℕ) : ℕ := n / P n

lemma cofactor_mul_P (n : ℕ) : cofactor n * P n = n :=
  Nat.div_mul_cancel (P_dvd n)

lemma cofactor_pos {n : ℕ} (hn : 1 ≤ n) : 0 < cofactor n :=
  Nat.div_pos (P_le_self n) (one_le_P hn)

/-- Consecutive cofactors are coprime for all `n ≥ 1`. -/
lemma coprime_cofactor_succ {n : ℕ} (_hn : 1 ≤ n) :
    Nat.Coprime (cofactor n) (cofactor (n + 1)) := by
  have hd1 : cofactor n ∣ n := Nat.div_dvd_of_dvd (P_dvd n)
  have hd2 : cofactor (n + 1) ∣ (n + 1) := Nat.div_dvd_of_dvd (P_dvd (n + 1))
  have hcop : Nat.Coprime n (n + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
  exact (hcop.coprime_dvd_left hd1).coprime_dvd_right hd2

/-- Cofactor Order Reversal (Part 1): if `cofactor (n + 1) < cofactor n`, then `P n < P (n + 1)`
and `delta n = 1`. -/
theorem delta_eq_one_of_cofactor_gt {n : ℕ} (hn : 1 ≤ n)
    (h : cofactor (n + 1) < cofactor n) : delta n = 1 := by
  apply delta_of_lt
  have h1 := cofactor_mul_P n
  have h2 := cofactor_mul_P (n + 1)
  have hb_pos : 0 < cofactor (n + 1) := cofactor_pos (by omega)
  have hle : cofactor (n + 1) + 1 ≤ cofactor n := h
  by_contra hnot
  have hPn : P (n + 1) ≤ P n := not_lt.mp hnot
  have hmul1 : cofactor (n + 1) * P (n + 1) ≤ cofactor (n + 1) * P n :=
    Nat.mul_le_mul_left _ hPn
  have hmul2 : (cofactor (n + 1) + 1) * P n ≤ cofactor n * P n :=
    Nat.mul_le_mul_right _ hle
  nlinarith

/-- Cofactor Order Reversal (Part 2): if `cofactor n < cofactor (n + 1)` and `1 < P n`,
then `P (n + 1) < P n` and `delta n = -1`. -/
theorem delta_eq_neg_one_of_cofactor_lt {n : ℕ} (hn : 2 ≤ n)
    (h : cofactor n < cofactor (n + 1)) : delta n = -1 := by
  apply delta_of_gt
  have h1 := cofactor_mul_P n
  have h2 := cofactor_mul_P (n + 1)
  have hPn2 : 2 ≤ P n := two_le_P hn
  have hle : cofactor n + 1 ≤ cofactor (n + 1) := h
  by_contra hnot
  have hPn : P n ≤ P (n + 1) := not_lt.mp hnot
  have hmul1 : (cofactor n + 1) * P n ≤ (cofactor n + 1) * P (n + 1) :=
    Nat.mul_le_mul_left _ hPn
  have hmul2 : (cofactor n + 1) * P (n + 1) ≤ cofactor (n + 1) * P (n + 1) :=
    Nat.mul_le_mul_right _ hle
  nlinarith

/-- Whenever `P m < m` for `m ≥ 2`, `m` is composite, so `m.minFac ^ 2 ≤ m` and `P (m / m.minFac) = P m`. -/
theorem minFac_sq_le_and_P_div_of_P_lt {m : ℕ} (hm : 2 ≤ m) (hP : P m < m) :
    m.minFac ^ 2 ≤ m ∧ P (m / m.minFac) = P m := by
  have hnot_prime : ¬m.Prime := by
    intro hp
    have h_eq : P m = m := Nat.Prime.maxPrimeFac_eq_self hp
    omega
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnot_prime
  have hdiv2 : 2 ≤ m / m.minFac := by
    have hmul : m.minFac * (m / m.minFac) = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
    have hmin2 : 2 ≤ m.minFac := (Nat.minFac_prime (by omega)).two_le
    nlinarith
  exact ⟨hsq, P_div_minFac hm hdiv2⟩

/-- Master Dichotomy Part 1: whenever `1 ≤ Y < P n`, `prefixAbove Y n = P n` (the single prime `P n`). -/
theorem prefixAbove_eq_P_of_lt_P {Y n : ℕ} (hY : 1 ≤ Y) (hYP : Y < P n) :
    prefixAbove Y n = P n := by
  have hn2 : 2 ≤ n := by
    have := P_le_self n
    omega
  set u := prefixAbove Y n
  have huP : P u = P n := P_prefixAbove hY hn2
  have hu2 : 2 ≤ u := by
    have := P_le_self u
    omega
  have hu_le : P u ≤ u := P_le_self u
  rcases eq_or_lt_of_le hu_le with h_eq | h_lt
  · rw [← huP, h_eq]
  · exfalso
    have hcomp := (minFac_sq_le_and_P_div_of_P_lt hu2 h_lt).2
    have hdiv_le : u / u.minFac ≤ Y := div_minFac_prefixAbove_le hY n
    have hP_le : P (u / u.minFac) ≤ u / u.minFac := P_le_self _
    omega

/-- Master Dichotomy Part 2: whenever `1 ≤ Y < n` and `P n ≤ Y`, the prefix `u = prefixAbove Y n`
lies strictly in `(Y, Y ^ 2]` with `u.minFac ≤ Y`. -/
theorem prefixAbove_le_sq_of_P_le {Y n : ℕ} (hY : 1 ≤ Y) (hYn : Y < n) (hPY : P n ≤ Y) :
    Y < prefixAbove Y n ∧ prefixAbove Y n ≤ Y * Y ∧ (prefixAbove Y n).minFac ≤ Y := by
  have hn2 : 2 ≤ n := by omega
  set u := prefixAbove Y n
  have hu_gt : Y < u := lt_prefixAbove hY hYn
  have hu2 : 2 ≤ u := by omega
  have huP : P u = P n := P_prefixAbove hY hn2
  have hPu_lt : P u < u := by omega
  have hsq : u.minFac ^ 2 ≤ u := (minFac_sq_le_and_P_div_of_P_lt hu2 hPu_lt).1
  have hmul : u.minFac * (u / u.minFac) = u := Nat.mul_div_cancel' (Nat.minFac_dvd u)
  have hdiv_le : u / u.minFac ≤ Y := div_minFac_prefixAbove_le hY n
  have hmin_le_div : u.minFac ≤ u / u.minFac := by nlinarith
  have hmin_le : u.minFac ≤ Y := hmin_le_div.trans hdiv_le
  refine ⟨hu_gt, ?_, hmin_le⟩
  rw [← hmul]
  exact Nat.mul_le_mul hmin_le hdiv_le

/-- Master Localization Theorem for the Lower Quadrant:
for EVERY `1 ≤ Y < n` with `P n ≤ Y * Y`, the prefix `prefixAbove Y n` lies strictly in `(Y, Y * Y]`. -/
theorem prefixAbove_mem_Ioc_sq_of_P_le_sq {Y n : ℕ}
    (hY : 1 ≤ Y) (hYn : Y < n) (hPY : P n ≤ Y * Y) :
    Y < prefixAbove Y n ∧ prefixAbove Y n ≤ Y * Y := by
  rcases le_or_gt (P n) Y with hle | hgt
  · exact ⟨(prefixAbove_le_sq_of_P_le hY hYn hle).1, (prefixAbove_le_sq_of_P_le hY hYn hle).2.1⟩
  · rw [prefixAbove_eq_P_of_lt_P hY hgt]
    exact ⟨hgt, hPY⟩

/-- For `n ≥ 3`, consecutive cofactors `n / P n` and `(n + 1) / P (n + 1)` are never equal. -/
lemma cofactor_ne_cofactor_succ {n : ℕ} (hn : 3 ≤ n) :
    cofactor n ≠ cofactor (n + 1) := by
  intro heq
  have hcop : Nat.Coprime (cofactor n) (cofactor (n + 1)) :=
    coprime_cofactor_succ (by omega)
  rw [heq, Nat.coprime_self] at hcop
  have hc1 : cofactor n = 1 := heq.trans hcop
  have hm1 := cofactor_mul_P n
  have hm2 := cofactor_mul_P (n + 1)
  rw [hc1, one_mul] at hm1
  rw [hcop, one_mul] at hm2
  have hp1 : n.Prime := hm1 ▸ prime_P (by omega)
  have hp2 : (n + 1).Prime := hm2 ▸ prime_P (by omega)
  have hodd1 : Odd n := hp1.odd_of_ne_two (by omega)
  have hodd2 : Odd (n + 1) := hp2.odd_of_ne_two (by omega)
  rcases hodd1 with ⟨k₁, hk₁⟩
  rcases hodd2 with ⟨k₂, hk₂⟩
  omega

/-- Upper-quadrant diagonal collision vanishing: whenever `2 ≤ a ≤ b` and `X * (b - a) ≤ a * (a + 1)`,
no `n ∈ Ico 1 X` can have both `P n ∈ (a, b]` and `P (n + 1) ∈ (a, b]`. -/
theorem bandInd_mul_bandInd_succ_eq_zero_of_large {X a b n : ℕ}
    (ha : 2 ≤ a) (hX : X * (b - a) ≤ a * (a + 1)) (hn : n ∈ Finset.Ico 1 X) :
    bandInd (a : ℝ) (b : ℝ) n * bandInd (a : ℝ) (b : ℝ) (n + 1) = 0 := by
  rw [Finset.mem_Ico] at hn
  by_contra hne
  rcases mul_ne_zero_iff.mp hne with ⟨hb1, hb2⟩
  unfold bandInd at hb1 hb2
  rw [if_neg (by omega : n ≠ 0)] at hb1
  rw [if_neg (by omega : n + 1 ≠ 0)] at hb2
  split_ifs at hb1 with hP1
  · split_ifs at hb2 with hP2
    · have hPn_gt : a < P n := Nat.cast_lt.mp hP1.1
      have hPn_le : P n ≤ b := Nat.cast_le.mp hP1.2
      have hPn1_gt : a < P (n + 1) := Nat.cast_lt.mp hP2.1
      have hPn1_le : P (n + 1) ≤ b := Nat.cast_le.mp hP2.2
      have hn3 : 3 ≤ n := by
        have := P_le_self n
        omega
      have hne_cof : cofactor n ≠ cofactor (n + 1) := cofactor_ne_cofactor_succ hn3
      have hm1_eq := cofactor_mul_P n
      have hm2_eq := cofactor_mul_P (n + 1)
      have hab : a ≤ b := by omega
      rcases lt_or_gt_of_ne hne_cof with hlt | hgt
      · have hle1 : (cofactor n + 1) * (a + 1) ≤ cofactor (n + 1) * P (n + 1) :=
          Nat.mul_le_mul hlt hPn1_gt
        have hle2 : cofactor n * P n ≤ cofactor n * b :=
          Nat.mul_le_mul_left _ hPn_le
        have hle3 : cofactor n * (a + 1) ≤ cofactor n * P n :=
          Nat.mul_le_mul_left _ hPn_gt
        nlinarith [Nat.sub_add_cancel hab]
      · have hle1 : (cofactor (n + 1) + 1) * (a + 1) ≤ cofactor n * P n :=
          Nat.mul_le_mul hgt hPn_gt
        have hle2 : cofactor (n + 1) * P (n + 1) ≤ cofactor (n + 1) * b :=
          Nat.mul_le_mul_left _ hPn1_le
        have hle3 : cofactor (n + 1) * (a + 1) ≤ cofactor (n + 1) * P (n + 1) :=
          Nat.mul_le_mul_left _ hPn1_gt
        nlinarith [Nat.sub_add_cancel hab]
    · exact hb2 rfl
  · exact hb1 rfl

/-- Helper bound for cofactor fiber cardinality: for `1 ≤ u ≤ U` and `1 ≤ a`,
`(u * d / a) * (d / u + 1) ≤ d * d / a + U * d / a`. -/
lemma mul_div_add_one_le {u U a d : ℕ} (hu : 1 ≤ u) (huU : u ≤ U) (ha : 1 ≤ a) :
    (u * d / a) * (d / u + 1) ≤ d * d / a + U * d / a := by
  rw [mul_add, mul_one]
  refine add_le_add ?_ (Nat.div_le_div_right (Nat.mul_le_mul_right d huU))
  rw [Nat.le_div_iff_mul_le ha]
  have h1 : (u * d / a) * a ≤ u * d := Nat.div_mul_le_self (u * d) a
  have h2 : (d / u) * u ≤ d := Nat.div_mul_le_self d u
  have h3 : ((u * d / a) * a) * ((d / u) * u) ≤ (u * d) * d :=
    Nat.mul_le_mul h1 h2
  have h4 : ((u * d / a) * (d / u) * a) * u ≤ (d * d) * u := by
    calc
      ((u * d / a) * (d / u) * a) * u = ((u * d / a) * a) * ((d / u) * u) := by ring
      _ ≤ (u * d) * d := h3
      _ = (d * d) * u := by ring
  exact Nat.le_of_mul_le_mul_right h4 hu

/-- Divisibility uniqueness lemma for cofactor fibers: if `gcd u v = 1`, `a + 1 ≤ q₁, q₂`,
`(q₁ - (a + 1)) / v = (q₂ - (a + 1)) / v`, and `v ∣ u * q₂ - u * q₁`, then `q₁ = q₂`. -/
lemma eq_of_div_eq_of_dvd_mul_sub {u v a q₁ q₂ : ℕ} (hcop : Nat.Coprime u v)
    (hq1 : a + 1 ≤ q₁) (hq2 : a + 1 ≤ q₂) (hq_le : q₁ ≤ q₂)
    (hdiv : (q₁ - (a + 1)) / v = (q₂ - (a + 1)) / v)
    (hdvd : v ∣ u * (q₂ - q₁)) :
    q₁ = q₂ := by
  have hv_dvd : v ∣ q₂ - q₁ := hcop.symm.dvd_of_dvd_mul_left hdvd
  rcases eq_or_lt_of_le hq_le with h_eq | h_lt
  · exact h_eq
  · exfalso
    have hpos : 0 < q₂ - q₁ := Nat.sub_pos_of_lt h_lt
    have hv_le : v ≤ q₂ - q₁ := Nat.le_of_dvd hpos hv_dvd
    have hv_pos : 0 < v := Nat.pos_of_dvd_of_pos hv_dvd hpos
    have h_add : q₁ - (a + 1) + v ≤ q₂ - (a + 1) := by omega
    have h_div_lt : (q₁ - (a + 1)) / v + 1 ≤ (q₂ - (a + 1)) / v := by
      rw [← Nat.add_div_right (q₁ - (a + 1)) hv_pos]
      exact Nat.div_le_div_right h_add
    omega

/-- Upper-quadrant diagonal collision bound in Nat via cofactor parameterization:
for any `2 ≤ a ≤ b`, the number of `n ∈ Ico 1 X` with `P n, P (n + 1) ∈ (a, b]` is at most
`2 * ((X / a) * ((b - a) ^ 2 / a + (X / a) * (b - a) / a))`. -/
theorem card_band_collision_le (X : ℕ) {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((Finset.Ico 1 X).filter (fun n => a < P n ∧ P n ≤ b ∧ a < P (n + 1) ∧ P (n + 1) ≤ b)).card ≤
      2 * ((X / a) * ((b - a) * (b - a) / a + (X / a) * (b - a) / a)) := by
  set S := (Finset.Ico 1 X).filter (fun n => a < P n ∧ P n ≤ b ∧ a < P (n + 1) ∧ P (n + 1) ≤ b)
  set S₁ := S.filter (fun n => cofactor n < cofactor (n + 1))
  set S₂ := S.filter (fun n => cofactor (n + 1) < cofactor n)
  have hS_sub : S ⊆ S₁ ∪ S₂ := by
    intro n hn
    simp only [S, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico] at hn ⊢
    have hn3 : 3 ≤ n := by
      have := P_le_self n
      omega
    rcases lt_or_gt_of_ne (cofactor_ne_cofactor_succ hn3) with hlt | hgt
    · exact Or.inl ⟨hn, hlt⟩
    · exact Or.inr ⟨hn, hgt⟩
  let F : ℕ → Finset (ℕ × ℕ) := fun u =>
    Finset.Icc 1 (u * (b - a) / a) ×ˢ Finset.range ((b - a) / u + 1)
  set T := (Finset.Icc 1 (X / a)).sigma F
  have hT_card : T.card ≤ (X / a) * ((b - a) * (b - a) / a + (X / a) * (b - a) / a) := by
    rw [Finset.card_sigma]
    have h_le : ∀ u ∈ Finset.Icc 1 (X / a),
        (F u).card ≤ (b - a) * (b - a) / a + (X / a) * (b - a) / a := by
      intro u hu
      rw [Finset.mem_Icc] at hu
      dsimp only [F]
      rw [Finset.card_product, Nat.card_Icc, Finset.card_range, Nat.add_sub_cancel]
      exact mul_div_add_one_le hu.1 hu.2 (by omega)
    calc
      ∑ u ∈ Finset.Icc 1 (X / a), (F u).card ≤
          (Finset.Icc 1 (X / a)).card • ((b - a) * (b - a) / a + (X / a) * (b - a) / a) :=
        Finset.sum_le_card_nsmul _ _ _ h_le
      _ = (X / a) * ((b - a) * (b - a) / a + (X / a) * (b - a) / a) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
  let f₁ : ℕ → Σ _ : ℕ, ℕ × ℕ := fun n =>
    ⟨cofactor n, (cofactor (n + 1) - cofactor n, (P n - (a + 1)) / cofactor (n + 1))⟩
  have hmaps₁ : Set.MapsTo f₁ ↑S₁ ↑T := by
    intro n hn
    dsimp only [f₁]
    simp only [S₁, S, T, F, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico,
      Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product, Finset.mem_range] at hn ⊢
    rcases hn with ⟨⟨⟨hn1, hnX⟩, hPn_gt, hPn_le, hPn1_gt, hPn1_le⟩, hlt⟩
    have hu_pos : 1 ≤ cofactor n := cofactor_pos (by omega)
    have hm1 := cofactor_mul_P n
    have hm2 := cofactor_mul_P (n + 1)
    have hu_le : cofactor n ≤ X / a := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have : cofactor n * a ≤ cofactor n * P n := Nat.mul_le_mul_left _ (by omega)
      omega
    have hdiff_le : cofactor (n + 1) - cofactor n ≤ cofactor n * (b - a) / a := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have h1 : cofactor (n + 1) * a + cofactor (n + 1) ≤ cofactor (n + 1) * P (n + 1) := by
        calc
          cofactor (n + 1) * a + cofactor (n + 1) = cofactor (n + 1) * (a + 1) := by ring
          _ ≤ cofactor (n + 1) * P (n + 1) := Nat.mul_le_mul_left _ hPn1_gt
      have h2 : cofactor n * P n ≤ cofactor n * b := Nat.mul_le_mul_left _ hPn_le
      have h3 : (cofactor (n + 1) - cofactor n) * a + cofactor n * a = cofactor (n + 1) * a :=
        Nat.sub_mul (cofactor (n + 1)) (cofactor n) a ▸ Nat.sub_add_cancel (Nat.mul_le_mul_right a (le_of_lt hlt))
      have h4 : cofactor n * (b - a) + cofactor n * a = cofactor n * b := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hab]
      omega
    have hdiv_lt : (P n - (a + 1)) / cofactor (n + 1) < (b - a) / cofactor n + 1 := by
      have h1 : P n - (a + 1) ≤ b - a := by omega
      have h2 : (P n - (a + 1)) / cofactor (n + 1) ≤ (b - a) / cofactor (n + 1) :=
        Nat.div_le_div_right h1
      have h3 : (b - a) / cofactor (n + 1) ≤ (b - a) / cofactor n :=
        Nat.div_le_div_left (le_of_lt hlt) hu_pos
      omega
    exact ⟨⟨hu_pos, hu_le⟩, ⟨Nat.sub_pos_of_lt hlt, hdiff_le⟩, hdiv_lt⟩
  have hinj₁ : Set.InjOn f₁ ↑S₁ := by
    intro n₁ hn₁ n₂ hn₂ hfeq
    simp only [S₁, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂
    have hu_eq : cofactor n₁ = cofactor n₂ := congr_arg Sigma.fst hfeq
    have hd_eq : cofactor (n₁ + 1) - cofactor n₁ = cofactor (n₂ + 1) - cofactor n₂ :=
      congr_arg (fun x => x.snd.1) hfeq
    have hk_eq : (P n₁ - (a + 1)) / cofactor (n₁ + 1) = (P n₂ - (a + 1)) / cofactor (n₂ + 1) :=
      congr_arg (fun x => x.snd.2) hfeq
    have hv_eq : cofactor (n₁ + 1) = cofactor (n₂ + 1) := by
      have h1 := hn₁.2
      have h2 := hn₂.2
      omega
    have hcop : Nat.Coprime (cofactor n₁) (cofactor (n₁ + 1)) :=
      coprime_cofactor_succ (by omega)
    have hm1 := cofactor_mul_P n₁
    have hm2 := cofactor_mul_P n₂
    have hm1' := cofactor_mul_P (n₁ + 1)
    have hm2' := cofactor_mul_P (n₂ + 1)
    rw [← hu_eq] at hm2
    rw [← hv_eq] at hm2'
    have hq_eq : P n₁ = P n₂ := by
      rcases le_total (P n₁) (P n₂) with hle | hle
      · apply eq_of_div_eq_of_dvd_mul_sub hcop hn₁.1.2.1 hn₂.1.2.1 hle
        · rw [← hv_eq] at hk_eq
          exact hk_eq
        · refine ⟨P (n₂ + 1) - P (n₁ + 1), ?_⟩
          have hsub : cofactor n₁ * (P n₂ - P n₁) = n₂ - n₁ := by
            rw [Nat.mul_sub_left_distrib, hm2, hm1]
          have hsub2 : cofactor (n₁ + 1) * (P (n₂ + 1) - P (n₁ + 1)) = (n₂ + 1) - (n₁ + 1) := by
            rw [Nat.mul_sub_left_distrib, hm2', hm1']
          omega
      · symm
        apply eq_of_div_eq_of_dvd_mul_sub hcop hn₂.1.2.1 hn₁.1.2.1 hle
        · rw [← hv_eq] at hk_eq
          exact hk_eq.symm
        · refine ⟨P (n₁ + 1) - P (n₂ + 1), ?_⟩
          have hsub : cofactor n₁ * (P n₁ - P n₂) = n₁ - n₂ := by
            rw [Nat.mul_sub_left_distrib, hm1, hm2]
          have hsub2 : cofactor (n₁ + 1) * (P (n₁ + 1) - P (n₂ + 1)) = (n₁ + 1) - (n₂ + 1) := by
            rw [Nat.mul_sub_left_distrib, hm1', hm2']
          omega
    rw [← hm1, ← hm2, hq_eq]
  have hS1_card : S₁.card ≤ T.card := Finset.card_le_card_of_injOn f₁ hmaps₁ hinj₁
  let f₂ : ℕ → Σ _ : ℕ, ℕ × ℕ := fun n =>
    ⟨cofactor (n + 1), (cofactor n - cofactor (n + 1), (P (n + 1) - (a + 1)) / cofactor n)⟩
  have hmaps₂ : Set.MapsTo f₂ ↑S₂ ↑T := by
    intro n hn
    dsimp only [f₂]
    simp only [S₂, S, T, F, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico,
      Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product, Finset.mem_range] at hn ⊢
    rcases hn with ⟨⟨⟨hn1, hnX⟩, hPn_gt, hPn_le, hPn1_gt, hPn1_le⟩, hlt⟩
    have hv_pos : 1 ≤ cofactor (n + 1) := cofactor_pos (by omega)
    have hm1 := cofactor_mul_P n
    have hm2 := cofactor_mul_P (n + 1)
    have hv_le : cofactor (n + 1) ≤ X / a := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have h1 : cofactor (n + 1) * a + cofactor (n + 1) ≤ cofactor (n + 1) * P (n + 1) := by
        calc
          cofactor (n + 1) * a + cofactor (n + 1) = cofactor (n + 1) * (a + 1) := by ring
          _ ≤ cofactor (n + 1) * P (n + 1) := Nat.mul_le_mul_left _ hPn1_gt
      omega
    have hdiff_le : cofactor n - cofactor (n + 1) ≤ cofactor (n + 1) * (b - a) / a := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have h1 : cofactor n * a + cofactor n ≤ cofactor n * P n := by
        calc
          cofactor n * a + cofactor n = cofactor n * (a + 1) := by ring
          _ ≤ cofactor n * P n := Nat.mul_le_mul_left _ hPn_gt
      have h2 : cofactor (n + 1) * P (n + 1) ≤ cofactor (n + 1) * b :=
        Nat.mul_le_mul_left _ hPn1_le
      have h3 : (cofactor n - cofactor (n + 1)) * a + cofactor (n + 1) * a = cofactor n * a :=
        Nat.sub_mul (cofactor n) (cofactor (n + 1)) a ▸ Nat.sub_add_cancel (Nat.mul_le_mul_right a (le_of_lt hlt))
      have h4 : cofactor (n + 1) * (b - a) + cofactor (n + 1) * a = cofactor (n + 1) * b := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hab]
      omega
    have hdiv_lt : (P (n + 1) - (a + 1)) / cofactor n < (b - a) / cofactor (n + 1) + 1 := by
      have h1 : P (n + 1) - (a + 1) ≤ b - a := by omega
      have h2 : (P (n + 1) - (a + 1)) / cofactor n ≤ (b - a) / cofactor n :=
        Nat.div_le_div_right h1
      have h3 : (b - a) / cofactor n ≤ (b - a) / cofactor (n + 1) :=
        Nat.div_le_div_left (le_of_lt hlt) hv_pos
      omega
    exact ⟨⟨hv_pos, hv_le⟩, ⟨Nat.sub_pos_of_lt hlt, hdiff_le⟩, hdiv_lt⟩
  have hinj₂ : Set.InjOn f₂ ↑S₂ := by
    intro n₁ hn₁ n₂ hn₂ hfeq
    simp only [S₂, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂
    have hv_eq : cofactor (n₁ + 1) = cofactor (n₂ + 1) := congr_arg Sigma.fst hfeq
    have hd_eq : cofactor n₁ - cofactor (n₁ + 1) = cofactor n₂ - cofactor (n₂ + 1) :=
      congr_arg (fun x => x.snd.1) hfeq
    have hk_eq : (P (n₁ + 1) - (a + 1)) / cofactor n₁ = (P (n₂ + 1) - (a + 1)) / cofactor n₂ :=
      congr_arg (fun x => x.snd.2) hfeq
    have hu_eq : cofactor n₁ = cofactor n₂ := by
      have h1 := hn₁.2
      have h2 := hn₂.2
      omega
    have hcop : Nat.Coprime (cofactor (n₁ + 1)) (cofactor n₁) :=
      (coprime_cofactor_succ (by omega)).symm
    have hm1 := cofactor_mul_P n₁
    have hm2 := cofactor_mul_P n₂
    have hm1' := cofactor_mul_P (n₁ + 1)
    have hm2' := cofactor_mul_P (n₂ + 1)
    rw [← hu_eq] at hm2
    rw [← hv_eq] at hm2'
    have hq_eq : P (n₁ + 1) = P (n₂ + 1) := by
      rcases le_total (P (n₁ + 1)) (P (n₂ + 1)) with hle | hle
      · apply eq_of_div_eq_of_dvd_mul_sub hcop hn₁.1.2.2.2.1 hn₂.1.2.2.2.1 hle
        · rw [← hu_eq] at hk_eq
          exact hk_eq
        · refine ⟨P n₂ - P n₁, ?_⟩
          have hsub : cofactor (n₁ + 1) * (P (n₂ + 1) - P (n₁ + 1)) = (n₂ + 1) - (n₁ + 1) := by
            rw [Nat.mul_sub_left_distrib, hm2', hm1']
          have hsub2 : cofactor n₁ * (P n₂ - P n₁) = n₂ - n₁ := by
            rw [Nat.mul_sub_left_distrib, hm2, hm1]
          omega
      · symm
        apply eq_of_div_eq_of_dvd_mul_sub hcop hn₂.1.2.2.2.1 hn₁.1.2.2.2.1 hle
        · rw [← hu_eq] at hk_eq
          exact hk_eq.symm
        · refine ⟨P n₁ - P n₂, ?_⟩
          have hsub : cofactor (n₁ + 1) * (P (n₁ + 1) - P (n₂ + 1)) = (n₁ + 1) - (n₂ + 1) := by
            rw [Nat.mul_sub_left_distrib, hm1', hm2']
          have hsub2 : cofactor n₁ * (P n₁ - P n₂) = n₁ - n₂ := by
            rw [Nat.mul_sub_left_distrib, hm1, hm2]
          omega
    have hn_succ : n₁ + 1 = n₂ + 1 := by
      rw [← hm1', ← hm2', hq_eq]
    omega
  have hS2_card : S₂.card ≤ T.card := Finset.card_le_card_of_injOn f₂ hmaps₂ hinj₂
  calc
    S.card ≤ (S₁ ∪ S₂).card := Finset.card_le_card hS_sub
    _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
    _ ≤ T.card + T.card := add_le_add hS1_card hS2_card
    _ = 2 * T.card := by ring
    _ ≤ 2 * ((X / a) * ((b - a) * (b - a) / a + (X / a) * (b - a) / a)) :=
      Nat.mul_le_mul_left 2 hT_card

/-- Real-valued upper-quadrant diagonal collision bound: for `2 ≤ a ≤ b` in `ℕ`,
`∑_{n ∈ Ico 1 X} bandInd a b n * bandInd a b (n + 1) ≤ 2 * (b - a) ^ 2 * X / a ^ 2 + 2 * (b - a) * X ^ 2 / a ^ 3`. -/
theorem sum_bandInd_mul_bandInd_succ_le_of_cofactor (X : ℕ) {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico 1 X, bandInd (a : ℝ) (b : ℝ) n * bandInd (a : ℝ) (b : ℝ) (n + 1) ≤
      2 * ((b - a : ℕ) : ℝ) ^ 2 * (X : ℝ) / (a : ℝ) ^ 2 +
      2 * ((b - a : ℕ) : ℝ) * (X : ℝ) ^ 2 / (a : ℝ) ^ 3 := by
  set S := (Finset.Ico 1 X).filter (fun n => a < P n ∧ P n ≤ b ∧ a < P (n + 1) ∧ P (n + 1) ≤ b)
  have h_sum_eq :
      ∑ n ∈ Finset.Ico 1 X, bandInd (a : ℝ) (b : ℝ) n * bandInd (a : ℝ) (b : ℝ) (n + 1) =
        (S.card : ℝ) := by
    dsimp only [S]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Ico] at hn
    unfold bandInd
    rw [if_neg (by omega : n ≠ 0), if_neg (by omega : n + 1 ≠ 0)]
    simp only [Nat.cast_lt, Nat.cast_le]
    by_cases h1 : a < P n ∧ P n ≤ b <;> by_cases h2 : a < P (n + 1) ∧ P (n + 1) ≤ b
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1.1, h1.2, h2.1, h2.2⟩, mul_one]
    · rw [if_pos h1, if_neg h2, mul_zero, if_neg (fun h => h2 ⟨h.2.2.1, h.2.2.2⟩)]
    · rw [if_neg h1, zero_mul, if_neg (fun h => h1 ⟨h.1, h.2.1⟩)]
    · rw [if_neg h1, zero_mul, if_neg (fun h => h1 ⟨h.1, h.2.1⟩)]
  rw [h_sum_eq]
  have h_nat := card_band_collision_le X ha hab
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have h_div1 : ((X / a : ℕ) : ℝ) ≤ (X : ℝ) / (a : ℝ) := Nat.cast_div_le
  have h_div2 : (((b - a) * (b - a) / a : ℕ) : ℝ) ≤ ((b - a : ℕ) : ℝ) ^ 2 / (a : ℝ) := by
    refine (Nat.cast_div_le).trans ?_
    rw [Nat.cast_mul, sq]
  have h_div3 : (((X / a) * (b - a) / a : ℕ) : ℝ) ≤
      (X : ℝ) * ((b - a : ℕ) : ℝ) / (a : ℝ) ^ 2 := by
    refine (Nat.cast_div_le).trans ?_
    rw [Nat.cast_mul]
    have hmul : ((X / a : ℕ) : ℝ) * ((b - a : ℕ) : ℝ) ≤ ((X : ℝ) / (a : ℝ)) * ((b - a : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right h_div1 (by positivity)
    refine (div_le_div_of_nonneg_right hmul (le_of_lt ha_pos)).trans ?_
    rw [div_mul_eq_mul_div, div_div, ← sq]
  calc
    (S.card : ℝ) ≤ ((2 * ((X / a) * ((b - a) * (b - a) / a + (X / a) * (b - a) / a)) : ℕ) : ℝ) := by
      exact_mod_cast h_nat
    _ = 2 * ((X / a : ℕ) : ℝ) *
        ((((b - a) * (b - a) / a : ℕ) : ℝ) + (((X / a) * (b - a) / a : ℕ) : ℝ)) := by
      push_cast
      ring
    _ ≤ 2 * ((X : ℝ) / (a : ℝ)) *
        (((b - a : ℕ) : ℝ) ^ 2 / (a : ℝ) + (X : ℝ) * ((b - a : ℕ) : ℝ) / (a : ℝ) ^ 2) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left h_div1 (by norm_num))
        (add_le_add h_div2 h_div3) (by positivity) (by positivity)
    _ = 2 * ((b - a : ℕ) : ℝ) ^ 2 * (X : ℝ) / (a : ℝ) ^ 2 +
        2 * ((b - a : ℕ) : ℝ) * (X : ℝ) ^ 2 / (a : ℝ) ^ 3 := by
      ring

end Erdos371
