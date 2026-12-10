import Submission.CubeReduction

/-!
# A known subpower bound for the cube representation count

This file proves the elementary bound `R n ≤ 2 * n.divisors.card`, where
`R = CubeReduction.R`, and the standard divisor estimate
`∀ ε > 0, ∃ C > 0, ∀ n > 0, τ(n) ≤ C * n ^ ε`.
Consequently both `τ(n)` and `R(n)` are `o(n ^ ε)` for every positive real `ε`.

These are subpower bounds, not polylogarithmic bounds.  In particular, they do
not settle the polylogarithmic conjecture in Erdős 829.
-/

set_option autoImplicit false

namespace CubeBounds

open scoped BigOperators
open Asymptotics Filter

/-- The admissible sums are a subset of the divisors, so the exact reduction
immediately gives this standard upper bound for positive `n`. -/
theorem R_le_two_mul_divisors_card {n : ℕ} (hn : 0 < n) :
    CubeReduction.R n ≤ 2 * n.divisors.card := by
  classical
  apply (CubeReduction.R_le_two_mul_admissibleSums_card hn).trans
  apply Nat.mul_le_mul_left
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Bernoulli's inequality bounds a linear factor by any geometric progression
with base strictly greater than one, uniformly in the exponent. -/
private lemma exists_succ_le_mul_pow {a : ℝ} (ha : 1 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ e : ℕ, (e : ℝ) + 1 ≤ C * a ^ e := by
  have ha' : 0 < a - 1 := sub_pos.mpr ha
  refine ⟨1 + (a - 1)⁻¹, le_add_of_nonneg_right (inv_nonneg.mpr ha'.le), ?_⟩
  intro e
  have he : (e : ℝ) ≤ a ^ e / (a - 1) := by
    apply (le_div_iff₀ ha').mpr
    have h := one_add_mul_sub_le_pow (by linarith : -1 ≤ a) e
    linarith
  calc
    (e : ℝ) + 1 ≤ a ^ e / (a - 1) + a ^ e :=
      add_le_add he (one_le_pow₀ ha.le)
    _ = (1 + (a - 1)⁻¹) * a ^ e := by ring

/-- The standard uniform subpower bound for the divisor function.  The constant
may depend on `ε`, but not on the positive integer `n`. -/
theorem divisors_card_le_mul_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  classical
  obtain ⟨C, hC, hsmall⟩ :=
    exists_succ_le_mul_pow (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hε)
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ p : ℕ, B ≤ p → (2 : ℝ) ≤ (p : ℝ) ^ ε :=
    tendsto_atTop_atTop.mp
      ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop) 2
  have hlocal (p e : ℕ) (hp : 2 ≤ p) :
      (e : ℝ) + 1 ≤ (if p < B then C else 1) * ((p : ℝ) ^ ε) ^ e := by
    by_cases hpB : p < B
    · rw [if_pos hpB]
      apply (hsmall e).trans
      apply mul_le_mul_of_nonneg_left _ hC₀
      apply pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) ε)
      exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp) hε.le
    · rw [if_neg hpB, one_mul]
      calc
        (e : ℝ) + 1 ≤ (2 : ℝ) ^ e := by
          simpa only [show (2 : ℝ) - 1 = 1 by norm_num, mul_one, add_comm] using
            (one_add_mul_sub_le_pow (by norm_num : (-1 : ℝ) ≤ 2) e)
        _ ≤ ((p : ℝ) ^ ε) ^ e :=
          pow_le_pow_left₀ (by norm_num) (hB p (Nat.le_of_not_gt hpB)) e
  refine ⟨C ^ B, pow_pos (zero_lt_one.trans_le hC) B, ?_⟩
  intro n hn
  have hcard : (n.primeFactors.filter (fun p => p < B)).card ≤ B := by
    calc
      _ ≤ (Finset.range B).card := Finset.card_le_card (by
        intro p hp
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      _ = B := Finset.card_range B
  have hconstant : (∏ p ∈ n.primeFactors, if p < B then C else 1) ≤ C ^ B := by
    rw [← Finset.prod_filter]
    simpa only [Finset.prod_const] using pow_le_pow_right₀ hC hcard
  have hpower :
      (∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p) = (n : ℝ) ^ ε := by
    calc
      _ = (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) ^ ε := by
        simp_rw [Real.rpow_pow_comm (Nat.cast_nonneg _)]
        exact Real.finsetProd_rpow _ _ (by intro p hp; positivity) ε
      _ = (n : ℝ) ^ ε := by
        congr 1
        exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      rw [Nat.card_divisors hn.ne']
      simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_one]
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < B then C else 1) * ((p : ℝ) ^ ε) ^ n.factorization p := by
      apply Finset.prod_le_prod (by intro p hp; positivity)
      intro p hp
      exact hlocal p (n.factorization p) (Nat.prime_of_mem_primeFactors hp).two_le
    _ = (∏ p ∈ n.primeFactors, if p < B then C else 1) * (n : ℝ) ^ ε := by
      rw [Finset.prod_mul_distrib, hpower]
    _ ≤ C ^ B * (n : ℝ) ^ ε :=
      mul_le_mul_of_nonneg_right hconstant (Real.rpow_nonneg (Nat.cast_nonneg n) ε)

/-- Asymptotic form of the standard divisor bound. -/
theorem divisors_card_isBigO_rpow {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ => (n.divisors.card : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ ε) := by
  obtain ⟨C, _, hC⟩ := divisors_card_le_mul_rpow hε
  apply IsBigO.of_bound C
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simpa only [Real.norm_natCast,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) ε)] using hC n hn

/-- Strictly smaller real powers are little-o of larger real powers on the naturals. -/
private lemma natCast_rpow_isLittleO_of_lt {a b : ℝ} (hab : a < b) :
    (fun n : ℕ => (n : ℝ) ^ a) =o[atTop] (fun n : ℕ => (n : ℝ) ^ b) := by
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact fun hz => ((Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) b).ne' hz).elim
  · have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    dsimp only [Function.comp_def]
    rw [neg_sub, Real.rpow_sub (Nat.cast_pos.mpr hn)]

/-- The divisor function is little-o of every positive real power.
Use the uniform bound with exponent `ε / 2`, not just with exponent `ε`. -/
theorem divisors_card_isLittleO_rpow {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ => (n.divisors.card : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ ε) := by
  exact (divisors_card_isBigO_rpow (half_pos hε)).trans_isLittleO
    (natCast_rpow_isLittleO_of_lt (half_lt_self hε))

/-- The cube representation count is Big-O of the divisor function. -/
theorem R_isBigO_divisors_card :
    (fun n : ℕ => (CubeReduction.R n : ℝ)) =O[atTop]
      (fun n : ℕ => (n.divisors.card : ℝ)) := by
  apply IsBigO.of_bound 2
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [Real.norm_natCast]
  exact_mod_cast R_le_two_mul_divisors_card hn

/-- A uniform subpower upper bound for the ordered nonnegative cube count. -/
theorem R_le_mul_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (CubeReduction.R n : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C, hC, hbound⟩ := divisors_card_le_mul_rpow hε
  refine ⟨2 * C, mul_pos (by norm_num) hC, ?_⟩
  intro n hn
  calc
    (CubeReduction.R n : ℝ) ≤ 2 * (n.divisors.card : ℝ) := by
      exact_mod_cast R_le_two_mul_divisors_card hn
    _ ≤ 2 * (C * (n : ℝ) ^ ε) :=
      mul_le_mul_of_nonneg_left (hbound n hn) (by norm_num)
    _ = (2 * C) * (n : ℝ) ^ ε := (mul_assoc _ _ _).symm

/-- The known subpower Big-O bound for `CubeReduction.R`. -/
theorem R_isBigO_rpow {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ => (CubeReduction.R n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ ε) :=
  R_isBigO_divisors_card.trans (divisors_card_isBigO_rpow hε)

/-- The known subpower little-o bound for `CubeReduction.R`.
This does not assert the polylogarithmic bound conjectured in Erdős 829. -/
theorem R_isLittleO_rpow {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ => (CubeReduction.R n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ ε) :=
  R_isBigO_divisors_card.trans_isLittleO (divisors_card_isLittleO_rpow hε)

/-- Equivalently, `R(n) / n^ε` tends to zero for every `ε > 0`. -/
theorem tendsto_R_div_rpow {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (CubeReduction.R n : ℝ) / (n : ℝ) ^ ε)
      atTop (nhds 0) :=
  (R_isLittleO_rpow hε).tendsto_div_nhds_zero

/- Kernel dependency checks: no additional axioms or admitted proofs. -/
#print axioms R_le_two_mul_divisors_card
#print axioms exists_succ_le_mul_pow
#print axioms divisors_card_le_mul_rpow
#print axioms divisors_card_isBigO_rpow
#print axioms natCast_rpow_isLittleO_of_lt
#print axioms divisors_card_isLittleO_rpow
#print axioms R_isBigO_divisors_card
#print axioms R_le_mul_rpow
#print axioms R_isBigO_rpow
#print axioms R_isLittleO_rpow
#print axioms tendsto_R_div_rpow

end CubeBounds
