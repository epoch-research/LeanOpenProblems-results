import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical bounds for the anti-Fano family

We use `m = q / 64` and `d = q / 128`, with natural-number division. At
`q = 3 * 2^n` the order interval misses every power of two. For the chart
estimate we only need `q ≥ 2^60`, not that `q` has this particular form.
All chart counts and error budgets are natural numbers. Density and trimming
are stated over the reals so that the square root needs no rounding.
-/

namespace Erdos713.RigidityNums

/-- The two strict size bounds hold even with the floors and even for small positive `q`. -/
theorem scale_bounds {q : ℕ} (hq : 0 < q) :
    48 * (q / 64) < q ∧ 102 * (q / 128) < q := by
  constructor <;> omega

/-- The powers at most `2^(n+1)` are too small; those at least `2^(n+2)` are too large. -/
theorem no_pow_two {q n : ℕ} (hq : q = 3 * 2 ^ n) :
    ¬ ∃ j : ℕ, q ≤ 2 ^ j + 3 * (q / 64) ∧ 2 ^ j * (q - 6 * (q / 64)) ≤ q ^ 2 := by
  rintro ⟨j, hlo, hhi⟩
  have hx : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
  by_cases hj : j ≤ n + 1
  · have h : (2 : ℕ) ^ j ≤ 2 ^ n * 2 := by
      simpa only [pow_succ] using Nat.pow_le_pow_right (by decide : 0 < 2) hj
    omega
  · have hj' : n + 2 ≤ j := by omega
    have h : 4 * (2 : ℕ) ^ n ≤ 2 ^ j := calc
      _ = 2 ^ (n + 2) := by rw [pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hj'
    have hgap : 9 * 2 ^ n < 4 * (q - 6 * (q / 64)) := by omega
    apply (not_lt_of_ge hhi)
    calc
      q ^ 2 = (9 * 2 ^ n) * 2 ^ n := by rw [hq]; ring
      _ < (4 * (q - 6 * (q / 64))) * 2 ^ n := Nat.mul_lt_mul_of_pos_right hgap hx
      _ = (4 * 2 ^ n) * (q - 6 * (q / 64)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ h

/-- Uniform in `k`: increasing the shift `K` supplies any required lower bound `2^K`. -/
theorem family_parameters {k K q : ℕ} (hq : q = 3 * 2 ^ (k + K)) :
    2 ^ K ≤ q ∧ 48 * (q / 64) < q ∧ 102 * (q / 128) < q ∧
    ¬ ∃ j : ℕ, q ≤ 2 ^ j + 3 * (q / 64) ∧ 2 ^ j * (q - 6 * (q / 64)) ≤ q ^ 2 := by
  have hK : (2 : ℕ) ^ K ≤ 2 ^ (k + K) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0 < q := by rw [hq]; positivity
  obtain ⟨hm, hd⟩ := scale_bounds hpos
  exact ⟨by omega, hm, hd, no_pow_two hq⟩

/-- Per-chart budget `(d+1)m²` for the relative-row order estimate. -/
abbrev chartBudget (q : ℕ) : ℕ := (q / 128 + 1) * (q / 64) ^ 2

/-- A lower bound for the chart budget which does not require divisibility of `q`. -/
theorem cube_le_scaled_budget {q : ℕ} (hq : 64 ≤ q) : q ^ 3 ≤ 128 ^ 3 * chartBudget q := calc
  q ^ 3 = q * q ^ 2 := by ring
  _ ≤ (128 * (q / 128 + 1)) * (128 * (q / 64)) ^ 2 :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
  _ = _ := by unfold chartBudget; ring

/-- Real density gives the scaled natural deficit, including the case `q³ ≤ e`. -/
theorem scaled_deficit_of_density {q e : ℕ}
    (he : (1 - 1 / (2 : ℝ) ^ 50) * (q : ℝ) ^ 3 ≤ e) :
    2 ^ 50 * (q ^ 3 - e) ≤ q ^ 3 := by
  by_cases h : e ≤ q ^ 3
  · apply (Nat.cast_le (α := ℝ)).mp
    push_cast [Nat.cast_sub h]
    linarith only [he]
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge h)]

/-- The missing-pair bound is at most `q⁴ / 2^32` (in scaled form). -/
theorem scaled_missing_pairs {q e B : ℕ} (hq : 2 ^ 60 ≤ q)
    (he : 2 ^ 50 * (q ^ 3 - e) ≤ q ^ 3) (hB : B ≤ 2 * q * (q ^ 3 - e) + q ^ 3) :
    2 ^ 32 * B ≤ q ^ 4 := by
  refine (Nat.mul_le_mul_left (2 ^ 32) hB).trans ?_
  linarith only [Nat.mul_le_mul_left q he, Nat.mul_le_mul_right (q ^ 3) hq, Nat.zero_le (q ^ 4)]

/-- Aggregate chart estimate using only natural-number counts and a scaled deficit. -/
theorem aggregate_budget_scaled {q e B c A : ℕ} (hq : 2 ^ 60 ≤ q)
    (he : 2 ^ 50 * (q ^ 3 - e) ≤ q ^ 3) (hc : q ^ 5 ≤ 2 * c)
    (hB : B ≤ 2 * q * (q ^ 3 - e) + q ^ 3) (hA : A ≤ 200 * B * q ^ 4 + 200 * c * q ^ 2) :
    A ≤ c * chartBudget q := by
  have hb := scaled_missing_pairs hq he hB
  -- Absorb `B q⁴` via `(2^32 B)q⁴ ≤ q⁸ ≤ 2c q³`, and `c q²` via `2^60 c q² ≤ c q³`.
  have hs : 128 ^ 3 * A ≤ c * q ^ 3 := by
    linarith only [hA, Nat.mul_le_mul_right (q ^ 4) hb, Nat.mul_le_mul_right (q ^ 3) hc,
      Nat.mul_le_mul_left (c * q ^ 2) hq, Nat.zero_le (c * q ^ 3)]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 128 ^ 3)
  calc
    128 ^ 3 * A ≤ c * q ^ 3 := hs
    _ ≤ c * (128 ^ 3 * chartBudget q) := Nat.mul_le_mul_left c (cube_le_scaled_budget (by omega))
    _ = 128 ^ 3 * (c * chartBudget q) := by ac_rfl

/-- Aggregate chart estimate with the real density hypothesis supplied by trimming. -/
theorem aggregate_budget {q e B c A : ℕ} (hq : 2 ^ 60 ≤ q)
    (he : (1 - 1 / (2 : ℝ) ^ 50) * (q : ℝ) ^ 3 ≤ e) (hc : q ^ 5 ≤ 2 * c)
    (hB : B ≤ 2 * q * (q ^ 3 - e) + q ^ 3) (hA : A ≤ 200 * B * q ^ 4 + 200 * c * q ^ 2) :
    A ≤ c * chartBudget q :=
  aggregate_budget_scaled hq (scaled_deficit_of_density he) hc hB hA

/-- Average the combined error, so that both error contributions refer to the same chart. -/
theorem exists_good_chart {ι : Type*} (C : Finset ι) (D W : ι → ℕ) {q e B A : ℕ}
    (hq : 2 ^ 60 ≤ q) (he : (1 - 1 / (2 : ℝ) ^ 50) * (q : ℝ) ^ 3 ≤ e)
    (hc : q ^ 5 ≤ 2 * C.card) (hB : B ≤ 2 * q * (q ^ 3 - e) + q ^ 3)
    (hA : A ≤ 200 * B * q ^ 4 + 200 * C.card * q ^ 2)
    (hT : ∑ i ∈ C, (9 * D i + 3 * q * W i) ≤ A) :
    ∃ i ∈ C, 9 * D i + 3 * q * W i ≤ chartBudget q := by
  have hpow : 0 < q ^ 5 := pow_pos (by omega) _
  have hC : C.Nonempty := Finset.card_pos.mp (by omega)
  apply Finset.exists_le_of_sum_le (g := fun _ ↦ chartBudget q) hC
  simpa using hT.trans (aggregate_budget hq he hc hB hA)

/-- With deficit at most `q³ / 2^200`, the square-root retention bound already
exceeds the required chart density. No lower bound on `E` is needed. -/
theorem trim_lower_bound {q E : ℝ} (hq : 2 ^ 200 ≤ q) (hE : E ≤ q ^ 3 / 2 ^ 200) :
    (1 - 1 / (2 : ℝ) ^ 50) * q ^ 3 ≤ q ^ 3 - E - 2 * √(q ^ 2 * (2 * q * E + q ^ 3)) := by
  have hq₀ : 0 ≤ q := le_trans (by norm_num) hq
  have hroot : √(q ^ 2 * (2 * q * E + q ^ 3)) ≤ q ^ 3 / 2 ^ 52 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    -- The radicand is `2q³E + q⁵`, at most `3q⁶ / 2^200`.
    linarith only [mul_le_mul_of_nonneg_left hE (pow_nonneg hq₀ 3),
      mul_le_mul_of_nonneg_right hq (pow_nonneg hq₀ 5), pow_nonneg hq₀ 6]
  linarith only [hE, hroot, pow_nonneg hq₀ 3]

/-- Taking `E = q³ - e` gives the trimmed density in terms of the untrimmed count `e`. -/
theorem trimmed_density {q e e' : ℝ} (hq : 2 ^ 200 ≤ q)
    (he : (1 - 1 / (2 : ℝ) ^ 200) * q ^ 3 ≤ e)
    (htrim : e - 2 * √(q ^ 2 * (2 * q * (q ^ 3 - e) + q ^ 3)) ≤ e') :
    (1 - 1 / (2 : ℝ) ^ 50) * q ^ 3 ≤ e' := by
  have hE : q ^ 3 - e ≤ q ^ 3 / 2 ^ 200 := by linarith only [he]
  apply (trim_lower_bound hq hE).trans
  simpa only [sub_sub_cancel] using htrim

end Erdos713.RigidityNums
