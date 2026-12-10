import FormalConjecturesUtil

/-! Analytic reductions for logarithmic counting exponents. -/

open Filter Set
open scoped Topology

namespace Erdos1057

/-- Eventual lower bounds by every power smaller than one imply a logarithmic
exponent of one, provided the counting function is eventually bounded by `x`. -/
theorem tendsto_log_div_log_of_power_lower_bounds
    (C : ℝ → ℝ)
    (hupper : ∀ᶠ x in atTop, C x ≤ x)
    (hlower : ∀ a : ℝ, a < 1 → ∀ᶠ x in atTop, x ^ a ≤ C x) :
    Tendsto (fun x ↦ Real.log (C x) / Real.log x) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have ha' : (a + 1) / 2 < 1 := by linarith
    filter_upwards [hlower ((a + 1) / 2) ha', eventually_gt_atTop (1 : ℝ)] with x hlow hx
    have hx0 : 0 < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos hx
    have hloglow := Real.log_le_log (Real.rpow_pos_of_pos hx0 ((a + 1) / 2)) hlow
    rw [Real.log_rpow hx0] at hloglow
    have hratio : (a + 1) / 2 ≤ Real.log (C x) / Real.log x :=
      (le_div_iff₀ hlogx).mpr hloglow
    linarith
  · intro b hb
    filter_upwards [hupper, hlower 0 (by norm_num), eventually_gt_atTop (1 : ℝ)] with x hu hl hx
    have hC : 0 < C x := by simpa using (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (by simpa using hl))
    have hlogx : 0 < Real.log x := Real.log_pos hx
    have hlogupper := Real.log_le_log hC hu
    have hratio : Real.log (C x) / Real.log x ≤ 1 := by
      apply (div_le_iff₀ hlogx).mpr
      simpa using hlogupper
    exact lt_of_le_of_lt hratio hb

/-- A nonnegative function of logarithmic exponent one eventually exceeds every
power smaller than one. -/
theorem power_lower_bounds_of_tendsto_log_div_log
    (C : ℝ → ℝ)
    (hnonneg : ∀ᶠ x in atTop, 0 ≤ C x)
    (h : Tendsto (fun x ↦ Real.log (C x) / Real.log x) atTop (𝓝 1)) :
    ∀ a : ℝ, a < 1 → ∀ᶠ x in atTop, x ^ a ≤ C x := by
  intro a ha
  have hmax : max a 0 < (1 : ℝ) := max_lt ha (by norm_num)
  have hlow := (tendsto_order.mp h).1 (max a 0) hmax
  filter_upwards [hnonneg, hlow, eventually_gt_atTop (1 : ℝ)] with x hCnonneg hxratio hx
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hratio0 : 0 < Real.log (C x) / Real.log x := lt_of_le_of_lt (le_max_right a 0) hxratio
  have hCne : C x ≠ 0 := by
    intro hzero
    simp [hzero] at hratio0
  have hCpos : 0 < C x := lt_of_le_of_ne hCnonneg (Ne.symm hCne)
  have halog : a * Real.log x ≤ Real.log (C x) := by
    have haRatio : a < Real.log (C x) / Real.log x := lt_of_le_of_lt (le_max_left a 0) hxratio
    exact le_of_lt ((lt_div_iff₀ hlogx).mp haRatio)
  rw [Real.rpow_def_of_pos hx0]
  apply (Real.le_log_iff_exp_le hCpos).mp
  simpa [mul_comm] using halog

/-- For nonnegative counting functions bounded by `x`, the logarithmic exponent
one conjecture is precisely the family of eventual power lower bounds. -/
theorem tendsto_log_div_log_iff_power_lower_bounds
    (C : ℝ → ℝ)
    (hnonneg : ∀ᶠ x in atTop, 0 ≤ C x)
    (hupper : ∀ᶠ x in atTop, C x ≤ x) :
    Tendsto (fun x ↦ Real.log (C x) / Real.log x) atTop (𝓝 1) ↔
      ∀ a : ℝ, a < 1 → ∀ᶠ x in atTop, x ^ a ≤ C x := by
  exact ⟨power_lower_bounds_of_tendsto_log_div_log C hnonneg,
    tendsto_log_div_log_of_power_lower_bounds C hupper⟩

/-- Bounded real counting sets of natural numbers are finite. -/
theorem finite_real_counting_set (P : ℕ → Prop) (x : ℝ) :
    {n : ℕ | P n ∧ (n : ℝ) ≤ x}.Finite := by
  apply (Set.finite_Iic ⌊x⌋₊).subset
  intro n hn
  exact Nat.le_floor hn.2

/-- A real counting function supported on positive integers is bounded by `x`. -/
theorem real_counting_set_ncard_le
    (P : ℕ → Prop) (hP : ∀ n, P n → 0 < n) (x : ℝ) (hx : 0 ≤ x) :
    ({n : ℕ | P n ∧ (n : ℝ) ≤ x}.ncard : ℝ) ≤ x := by
  have hsub : {n : ℕ | P n ∧ (n : ℝ) ≤ x} ⊆ (Finset.Ioc 0 ⌊x⌋₊ : Set ℕ) := by
    intro n hn
    simpa only [Finset.mem_coe, Finset.mem_Ioc] using ⟨hP n hn.1, Nat.le_floor hn.2⟩
  have hcard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  simp only [Set.ncard_coe_finset, Nat.card_Ioc, Nat.sub_zero] at hcard
  exact le_trans (Nat.cast_le.mpr hcard) (Nat.floor_le hx)

/-- A Carmichael number is greater than one. -/
theorem one_lt_of_isCarmichael {n : ℕ} (hn : IsCarmichael n) : 1 < n :=
  (hn 1 (by norm_num) (Nat.coprime_one_right n)).2.2

end Erdos1057
