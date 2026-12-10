import Submission.Erdos126Investigation
import Submission.Erdos126Baseline

/-!
# Elementary growth and exact reformulations for Erdős problem 126

This file proves reductions only, not the ratio-limit assertion of the problem.
It imports neither `Submission.Spec` nor any unfinished target theorem.
The definitions in `Erdos126Investigation` are used throughout.
-/

namespace Erdos126Reduction

open Filter Finset Erdos126Investigation

/-- The baseline bound, transported to the investigation's definition. -/
theorem card_le_two_pow_countPrimes_add_one (A : Finset ℕ) :
    A.card ≤ 2 ^ countPrimes A + 1 :=
  Erdos126Baseline.card_le_two_pow_countPrimes_add_one A

/-- A minimizing set transfers the elementary exponential bound to every maximal `f`. -/
theorem le_two_pow_maximal_add_one {f : ℕ → ℕ} (hf : IsMaximal f) (n : ℕ) :
    n ≤ 2 ^ f n + 1 := by
  obtain ⟨_, A, hA, hcount⟩ := (maximal_iff_attained f).mp hf n
  simpa only [hA, hcount] using card_le_two_pow_countPrimes_add_one A

/-- An explicit threshold for growth of the maximal function. -/
theorem lt_maximal_of_two_pow_add_one_lt {f : ℕ → ℕ} (hf : IsMaximal f)
    {k n : ℕ} (hn : 2 ^ k + 1 < n) : k < f n := by
  by_contra h
  have hpow : 2 ^ f n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  have := le_two_pow_maximal_add_one hf n
  omega

/-- The elementary bound implies `f(n) → ∞`, which is weaker than the target ratio limit. -/
theorem maximal_tendsto_atTop {f : ℕ → ℕ} (hf : IsMaximal f) :
    Tendsto f atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro k
  refine ⟨2 ^ k + 2, fun n hn ↦ ?_⟩
  exact (lt_maximal_of_two_pow_add_one_lt hf (by omega)).le

/-- An analytic reformulation with no unspecified multiplicative constant.
This lemma does not use maximality or any number-theoretic input. -/
theorem ratio_tendsto_iff_eventually_le_exp (f : ℕ → ℕ) :
    Tendsto (fun n ↦ (f n : ℝ) / Real.log (n : ℝ)) atTop atTop ↔
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ Real.exp (ε * (f n : ℝ)) := by
  constructor
  · intro h ε hε
    filter_upwards [h.eventually_ge_atTop ε⁻¹, eventually_ge_atTop (2 : ℕ)] with n hn hn2
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    apply Real.le_exp_of_log_le
    have hmul := (le_div_iff₀ hlog).mp hn
    calc
      Real.log (n : ℝ) = ε * (ε⁻¹ * Real.log (n : ℝ)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
      _ ≤ ε * (f n : ℝ) := mul_le_mul_of_nonneg_left hmul hε.le
  · intro h
    apply tendsto_atTop.mpr
    intro b
    let M : ℝ := max b 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
    filter_upwards [h M⁻¹ (inv_pos.mpr hM), eventually_ge_atTop (2 : ℕ)] with n hn hn2
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hn0 : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn1
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hlog_le : Real.log (n : ℝ) ≤ M⁻¹ * (f n : ℝ) :=
      (Real.log_le_iff_le_exp hn0).mpr hn
    apply (le_div_iff₀ hlog).mpr
    calc
      b * Real.log (n : ℝ) ≤ M * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left b 1) hlog.le
      _ ≤ (f n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlog_le hM.le
        simpa only [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul] using this

/-- Exact sufficiently-large-cardinality formulation of the ratio target. -/
theorem ratio_tendsto_iff_eventually_card_le_exp {f : ℕ → ℕ} (hf : IsMaximal f) :
    Tendsto (fun n ↦ (f n : ℝ) / Real.log (n : ℝ)) atTop atTop ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ A : Finset ℕ, N ≤ A.card →
        (A.card : ℝ) ≤ Real.exp (ε * (countPrimes A : ℝ)) := by
  rw [ratio_tendsto_iff_eventually_le_exp]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h ε hε)
    refine ⟨N, fun A hA ↦ ?_⟩
    calc
      (A.card : ℝ) ≤ Real.exp (ε * (f A.card : ℝ)) := hN A.card hA
      _ ≤ Real.exp (ε * (countPrimes A : ℝ)) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((hf A.card).1 A rfl)) hε.le
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨_, A, hA, hcount⟩ := (maximal_iff_attained f).mp hf n
    simpa only [hA, hcount] using hN A (hA.symm ▸ hn)

/-- The exact uniform subexponential criterion requested in the problem reduction.
Neither side of this equivalence is asserted unconditionally. -/
theorem ratio_tendsto_iff_uniform_subexponential {f : ℕ → ℕ} (hf : IsMaximal f) :
    Tendsto (fun n ↦ (f n : ℝ) / Real.log (n : ℝ)) atTop atTop ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℕ,
        (A.card : ℝ) ≤ C * Real.exp (ε * (countPrimes A : ℝ)) := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := (ratio_tendsto_iff_eventually_card_le_exp hf).mp h ε hε
    have hC : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    refine ⟨(N : ℝ) + 1, hC, fun A ↦ ?_⟩
    by_cases hNA : N ≤ A.card
    · calc
        (A.card : ℝ) ≤ Real.exp (ε * (countPrimes A : ℝ)) := hN A hNA
        _ ≤ ((N : ℝ) + 1) * Real.exp (ε * (countPrimes A : ℝ)) :=
          le_mul_of_one_le_left (Real.exp_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg N))
    · have hexp : 1 ≤ Real.exp (ε * (countPrimes A : ℝ)) :=
        Real.one_le_exp_iff.mpr (mul_nonneg hε.le (Nat.cast_nonneg _))
      calc
        (A.card : ℝ) ≤ (N : ℝ) + 1 := by
          exact_mod_cast (show A.card ≤ N + 1 by omega)
        _ ≤ ((N : ℝ) + 1) * Real.exp (ε * (countPrimes A : ℝ)) :=
          le_mul_of_one_le_right hC.le hexp
  · intro h
    apply (ratio_tendsto_iff_eventually_le_exp f).mpr
    intro ε hε
    obtain ⟨C, hC, hbound⟩ := h (ε / 2) (half_pos hε)
    have hgrowth : Tendsto (fun n ↦ ε / 2 * (f n : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (maximal_tendsto_atTop hf)).const_mul_atTop
        (half_pos hε)
    filter_upwards [hgrowth.eventually_ge_atTop (Real.log C)] with n hn
    have hCexp : C ≤ Real.exp (ε / 2 * (f n : ℝ)) :=
      (Real.log_le_iff_le_exp hC).mp hn
    obtain ⟨_, A, hA, hcount⟩ := (maximal_iff_attained f).mp hf n
    have hnbound : (n : ℝ) ≤ C * Real.exp (ε / 2 * (f n : ℝ)) := by
      simpa only [hA, hcount] using hbound A
    calc
      (n : ℝ) ≤ C * Real.exp (ε / 2 * (f n : ℝ)) := hnbound
      _ ≤ Real.exp (ε / 2 * (f n : ℝ)) * Real.exp (ε / 2 * (f n : ℝ)) :=
        mul_le_mul_of_nonneg_right hCexp (Real.exp_nonneg _)
      _ = Real.exp (ε * (f n : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring


end Erdos126Reduction
