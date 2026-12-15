import FormalConjecturesUtil

/-!
# Basic Properties of Largest Prime Factor and Density Reduction for Erdős Problem 371

This module establishes basic properties of `Nat.maxPrimeFac` (`P`), proves that consecutive
positive integers never share the same largest prime factor (`P n ≠ P (n + 1)` for `n ≥ 1`),
defines `delta n = sgn(P(n+1) - P(n))`, and reduces `Erdos371.erdos_371` to showing that
`(∑ n ∈ Finset.Ico 1 b, delta n) / b → 0` as `b → ∞`.
-/

open Filter Topology BigOperators Set

namespace Erdos371

/-- Shorthand for `Nat.maxPrimeFac`. -/
abbrev P (n : ℕ) : ℕ := Nat.maxPrimeFac n

/-- The sign of `P (n + 1) - P n`, taking values in `{-1, 0, 1}`. -/
noncomputable def delta (n : ℕ) : ℝ :=
  if P n < P (n + 1) then 1 else if P (n + 1) < P n then -1 else 0

/-- Smoothness indicator `1_{P(n) ≤ y}` for `n ≥ 1` (and `0` at `n = 0`). -/
noncomputable def smoothInd (y : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else if (P n : ℝ) ≤ y then 1 else 0

/-- Band indicator `1_{y < P(n) ≤ z}` for `n ≥ 1` (and `0` at `n = 0`). -/
noncomputable def bandInd (y z : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else if y < (P n : ℝ) ∧ (P n : ℝ) ≤ z then 1 else 0

@[simp]
lemma P_zero : P 0 = 0 := Nat.maxPrimeFac_zero

@[simp]
lemma P_one : P 1 = 1 := Nat.maxPrimeFac_one

@[simp]
lemma P_two : P 2 = 2 := Nat.Prime.maxPrimeFac_eq_self Nat.prime_two

lemma prime_P {n : ℕ} (hn : 2 ≤ n) : (P n).Prime :=
  Nat.prime_maxPrimeFac_of_one_lt n hn

lemma two_le_P {n : ℕ} (hn : 2 ≤ n) : 2 ≤ P n :=
  (prime_P hn).two_le

lemma one_le_P {n : ℕ} (hn : 1 ≤ n) : 1 ≤ P n := by
  rcases eq_or_lt_of_le hn with rfl | h2
  · simp
  · exact le_trans (by norm_num) (two_le_P h2)

lemma P_dvd (n : ℕ) : P n ∣ n := Nat.maxPrimeFac_dvd

/-- For every `n ≥ 1`, consecutive integers have distinct largest prime factors. -/
lemma P_ne_P_succ {n : ℕ} (hn : 1 ≤ n) : P n ≠ P (n + 1) := by
  rcases eq_or_lt_of_le hn with rfl | h2
  · simp [P_two]
  · intro h_eq
    have hp : (P n).Prime := prime_P h2
    have hd1 : P n ∣ n := P_dvd n
    have hd2 : P n ∣ (n + 1) := h_eq ▸ P_dvd (n + 1)
    have hd_one : P n ∣ 1 := (Nat.dvd_add_right hd1).mp hd2
    exact hp.not_dvd_one hd_one

lemma delta_zero : delta 0 = 1 := by
  unfold delta
  simp

lemma delta_of_lt {n : ℕ} (h : P n < P (n + 1)) : delta n = 1 := by
  unfold delta
  exact if_pos h

lemma delta_of_gt {n : ℕ} (h : P (n + 1) < P n) : delta n = -1 := by
  unfold delta
  rw [if_neg (not_lt_of_gt h), if_pos h]

lemma delta_eq_one_or_neg_one {n : ℕ} (hn : 1 ≤ n) : delta n = 1 ∨ delta n = -1 := by
  rcases lt_or_gt_of_ne (P_ne_P_succ hn) with hlt | hgt
  · exact Or.inl (delta_of_lt hlt)
  · exact Or.inr (delta_of_gt hgt)

lemma abs_delta_le_one (n : ℕ) : |delta n| ≤ 1 := by
  unfold delta
  split_ifs <;> norm_num

lemma abs_delta_eq_one {n : ℕ} (hn : 1 ≤ n) : |delta n| = 1 := by
  rcases delta_eq_one_or_neg_one hn with h | h <;> simp [h]

/-- Exact relationship between the indicator `1_{P(n) < P(n+1)}` and `delta n` for `n ≥ 1`. -/
lemma ind_lt_eq_half_add_delta {n : ℕ} (hn : 1 ≤ n) :
    (if P n < P (n + 1) then (1 : ℝ) else 0) = (1 + delta n) / 2 := by
  rcases lt_or_gt_of_ne (P_ne_P_succ hn) with hlt | hgt
  · rw [if_pos hlt, delta_of_lt hlt]
    ring
  · rw [if_neg (not_lt_of_gt hgt), delta_of_gt hgt]
    ring

/-- Expressing the cardinality of `{n < b : P(n) < P(n+1)}` via the sum of `delta`. -/
lemma ncard_lt_Iio_eq (b : ℕ) (hb : 1 ≤ b) :
    (({ n : ℕ | P n < P (n + 1) } ∩ Set.univ) ∩ Iio b).ncard =
      1 + ((Finset.Ico 1 b).filter (fun n => P n < P (n + 1))).card := by
  have h_set : (({ n : ℕ | P n < P (n + 1) } ∩ Set.univ) ∩ Iio b) =
      ↑(insert 0 ((Finset.Ico 1 b).filter (fun n => P n < P (n + 1)))) := by
    ext n
    simp only [mem_inter_iff, mem_univ, and_true, mem_Iio, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico]
    change (P n < P (n + 1) ∧ n < b) ↔ _
    constructor
    · rintro ⟨hP, hnb⟩
      rcases eq_or_ne n 0 with rfl | hn0
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨Nat.pos_of_ne_zero hn0, hnb⟩, hP⟩
    · rintro (rfl | ⟨⟨_, hnb⟩, hP⟩)
      · exact ⟨by simp, hb⟩
      · exact ⟨hP, hnb⟩
  rw [h_set, Set.ncard_coe_finset, Finset.card_insert_of_notMem]
  · ring
  · simp

lemma card_filter_lt_eq_sum_delta (b : ℕ) :
    (((Finset.Ico 1 b).filter (fun n => P n < P (n + 1))).card : ℝ) =
      ((b - 1 : ℕ) : ℝ) / 2 + (∑ n ∈ Finset.Ico 1 b, delta n) / 2 := by
  have h1 : (((Finset.Ico 1 b).filter (fun n => P n < P (n + 1))).card : ℝ) =
      ∑ n ∈ Finset.Ico 1 b, (if P n < P (n + 1) then (1 : ℝ) else 0) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  have h2 : ∑ n ∈ Finset.Ico 1 b, (if P n < P (n + 1) then (1 : ℝ) else 0) =
      ∑ n ∈ Finset.Ico 1 b, (1 + delta n) / 2 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Ico] at hn
    exact ind_lt_eq_half_add_delta hn.1
  rw [h1, h2]
  simp only [add_div, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
    ← Finset.sum_div]
  ring

lemma partialDensity_eq (b : ℕ) (hb : 1 ≤ b) :
    ({ n : ℕ | P (n + 1) > P n }.partialDensity Set.univ b) =
      (1 : ℝ) / 2 + (1 : ℝ) / (2 * (b : ℝ)) +
        ((∑ n ∈ Finset.Ico 1 b, delta n) / (b : ℝ)) / 2 := by
  unfold Set.partialDensity
  have h_denom : (Set.univ ∩ Iio b).ncard = b := by
    rw [Set.univ_inter]
    have h_iio : (Iio b : Set ℕ) = ↑(Finset.range b) := by
      ext x; simp
    rw [h_iio, Set.ncard_coe_finset, Finset.card_range]
  have h_num : (({ n : ℕ | P (n + 1) > P n } ∩ Set.univ) ∩ Iio b).ncard =
      1 + ((Finset.Ico 1 b).filter (fun n => P n < P (n + 1))).card :=
    ncard_lt_Iio_eq b hb
  rw [h_denom, h_num, Nat.cast_add, Nat.cast_one, card_filter_lt_eq_sum_delta]
  have hb_pos : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb_sub : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
    simpa using Nat.cast_sub hb
  rw [hb_sub]
  field_simp [hb_pos]
  ring

/-- Reduction of `Erdos371.erdos_371` to the vanishing of the normalized sum of `delta`. -/
theorem hasDensity_half_of_tendsto_delta
    (h : Tendsto (fun b : ℕ => (∑ n ∈ Finset.Ico 1 b, delta n) / (b : ℝ)) atTop (𝓝 0)) :
    { n | Nat.maxPrimeFac (n + 1) > Nat.maxPrimeFac n }.HasDensity (1/2) := by
  rw [Set.HasDensity]
  have h_inv : Tendsto (fun b : ℕ => (1 : ℝ) / (2 * (b : ℝ))) atTop (𝓝 0) := by
    have h_b : Tendsto (fun b : ℕ => (b : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h_2b : Tendsto (fun b : ℕ => (2 : ℝ) * (b : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) h_b
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h_2b
  have h_sum : Tendsto (fun b : ℕ => (1 : ℝ) / 2 + (1 : ℝ) / (2 * (b : ℝ)) +
      ((∑ n ∈ Finset.Ico 1 b, delta n) / (b : ℝ)) / 2) atTop (𝓝 (1/2)) := by
    have := (tendsto_const_nhds (x := (1 : ℝ) / 2)).add h_inv |>.add (h.div_const 2)
    simpa using this
  refine Filter.Tendsto.congr' ?_ h_sum
  filter_upwards [eventually_ge_atTop 1] with b hb
  exact (partialDensity_eq b hb).symm

end Erdos371
