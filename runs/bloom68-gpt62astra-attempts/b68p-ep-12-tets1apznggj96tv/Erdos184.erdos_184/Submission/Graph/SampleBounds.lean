import Submission.Graph.SampleFinite

/-!
# Budgets for polynomially many witnesses and for a powerset

Bounding each nonempty `k`-set's cost by `exp (-L*k)` lets us sum over
*all* subsets via the binomial theorem, without a cut enumeration or rounding.
-/

namespace CyclePartition.Sample

open Finset Real Filter

/-- A numerical cutoff for using polynomial versus logarithmic growth. -/
theorem eventually_mul_log_le_rpow (C : ℝ) (hC : 0 < C) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, C * log n ≤ (n : ℝ) ^ a := by
  have ho := ((isLittleO_log_rpow_atTop ha).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound (inv_pos.mpr hC)
  filter_upwards [ho] with n h
  change ‖log (n : ℝ)‖ ≤ C⁻¹ * ‖(n : ℝ) ^ a‖ at h
  rw [Real.norm_eq_abs, abs_of_nonneg (log_natCast_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)] at h
  calc C * log n ≤ C * (C⁻¹ * (n : ℝ) ^ a) := mul_le_mul_of_nonneg_left h hC.le
       _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]

theorem eventually_const_le_rpow (C : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) ^ a :=
  ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C

/-- Sum a per-subset cost bound over any family of nonempty subsets. The
right side `1/2` leaves room for a second family in the same sample. -/
theorem subset_budget {α : Type*} [DecidableEq α] (Q : Finset α) {I : Finset (Finset α)}
    (hI : I ⊆ Q.powerset.erase ∅) {L : ℝ} (hL : Q.card * exp (-L) ≤ 1/4)
    {f : Finset α → ℝ} (hf : ∀ U ∈ I, f U ≤ exp (-L * U.card)) :
    ∑ U ∈ I, f U < 1/2 := by
  classical
  let b := exp (-L)
  have hb : 0 ≤ b := (exp_pos _).le
  have hu (U : Finset α) : exp (-L * U.card) = b ^ U.card := by
    rw [mul_comm, exp_nat_mul]
  have hs := sum_erase_add Q.powerset (fun U => b ^ U.card) (empty_mem_powerset Q)
  have ht := sum_pow_mul_eq_add_pow b 1 Q
  simp only [one_pow, mul_one] at ht
  rw [ht, card_empty, pow_zero] at hs
  have hex : exp (1/4) < 3/2 := (exp_lt_two_add_div_two_sub (by norm_num : (0:ℝ) < 1/4)
    (by norm_num)).trans (by norm_num)
  calc ∑ U ∈ I, f U ≤ ∑ U ∈ I, b ^ U.card := sum_le_sum fun U h => (hf U h).trans_eq (hu U)
       _ ≤ ∑ U ∈ Q.powerset.erase ∅, b ^ U.card :=
          sum_le_sum_of_subset_of_nonneg hI fun U _ _ => pow_nonneg hb _
       _ = (b + 1) ^ Q.card - 1 := by linarith only [hs]
       _ ≤ exp (Q.card * b) - 1 := by
         rw [exp_nat_mul]
         gcongr
         exact add_one_le_exp _
       _ < 1/2 := by linarith only [(exp_le_exp.mpr hL).trans_lt hex]

/-- A convenient choice of `L` when the ambient order is at least four. -/
theorem budget_scale {q n : ℝ} (hqn : q ≤ n) (hn : 4 ≤ n) :
    q * exp (-(2 * log n)) ≤ 1/4 := by
  have hn0 : 0 < n := by linarith
  rw [exp_neg, two_mul, exp_add, exp_log hn0]
  calc q * (n * n)⁻¹ ≤ n * (n * n)⁻¹ := mul_le_mul_of_nonneg_right hqn (by positivity)
       _ = n⁻¹ := by field_simp
       _ ≤ (4:ℝ)⁻¹ := inv_anti₀ (by norm_num) hn
       _ = _ := by norm_num

end CyclePartition.Sample
