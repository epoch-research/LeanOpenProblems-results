import Submission.ActualLaw773
import Submission.SplitBudgetsTerminal
import Submission.SplitObserved

/-! # Structured positivity on the actual split-prime law

`trueInputs` supplies the scale and prime hypotheses for generating an atom comparison.
`structuredPositive` consumes such a comparison on the same sequence, with no hypothesis
at exceptional initial indices and no change of form, pool, or lift.
-/

namespace Erdos773.SplitActual
open Filter FlatScale

/-- Inputs for the true estimates. The numerator `M + 1` counts the entire closed dyad,
whereas the denominator counts only the selected primes. -/
structure TrueInputs : Prop where
  hM : Tendsto M atTop atTop
  hJ : Slow N (fun k => ((M k : ℝ) + 1) / (P k).card)
  hP : ∀ k, (P k).Nonempty
  hp : ∀ k, ∀ p ∈ P k, p.Prime ∧ M k < p ∧ p ≤ 2 * M k

theorem trueInputs : TrueInputs where
  hM := tendsto_M
  hP := P_nonempty
  hp k _ h := by
    obtain ⟨hlo, hhi, hprime, _⟩ := mem_P.mp h
    exact ⟨hprime, hlo, hhi⟩
  hJ := by
    apply ((Slow.const tendsto_N (by norm_num : (1 : ℝ) ≤ 2)).mul slow_pool_ratio).of_le
    · exact Eventually.of_forall fun k => (one_le_pool_ratio k).trans
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _))
    · refine Eventually.of_forall fun k => ?_
      have hm : (1 : ℝ) ≤ M k := by exact_mod_cast Nat.succ_le_of_lt (M_pos k)
      change ((M k : ℝ) + 1) / (P k).card ≤ 2 * ((M k : ℝ) / (P k).card)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [hm]) (Nat.cast_nonneg _)

/-- Apply the finite observed lower bound and the power-saving budgets to the literal
`ActualLaw.Q`; in particular no separate marginal, error-budget, or selection input is needed. -/
theorem structuredPositive_of_comparison {σ : ℝ} (hσ : 0 < σ)
    (hcmp : ∀ᶠ k in atTop, SplitObserved.AtomComparison (P k) (S k) (V k)
      (2 * (N k : ℝ) ^ (-σ))) : Terminal.StructuredPositive ActualLaw.Q := by
  apply SplitPSD.structuredPositive_of_finite_pow (M := M) (J := J) tendsto_M slow_pool_ratio hσ
  filter_upwards [hcmp] with k hc
  intro a b ha _ l m hl hm hs
  exact SplitObserved.lower_pow (two_le_M k) (P_nonempty k) (P_bounds k) ha hc l m hl hm hs

/-- The sole premise is one eventual atom comparison at some fixed positive saving. -/
theorem structuredPositive (hcmp : ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ k in atTop,
    SplitObserved.AtomComparison (P k) (S k) (V k) (2 * (N k : ℝ) ^ (-σ))) :
    Terminal.StructuredPositive ActualLaw.Q := by
  obtain ⟨σ, hσ, hc⟩ := hcmp
  exact structuredPositive_of_comparison hσ hc

end Erdos773.SplitActual
