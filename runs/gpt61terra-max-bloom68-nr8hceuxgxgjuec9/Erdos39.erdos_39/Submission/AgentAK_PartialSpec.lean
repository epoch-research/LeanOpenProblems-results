import Submission.AgentAK_LimDensity

/-!
# A restricted-epsilon version of Erdős problem 39

This is a partial result, not a proof of the conjecture: the same infinite
Sidon set works only for `ε > 1 / 2 - (sqrt 2 - 1)`, a strictly positive
threshold.  The conjecture requires every positive `ε`.
-/

open Filter Asymptotics

namespace AgentAKPartial

/-- The restriction on `ε` in the following theorem is genuinely nonvacuous. -/
theorem epsilonGap_pos : (0 : ℝ) < 1 / 2 - (Real.sqrt 2 - 1) := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- A single infinite Sidon set satisfies the conjectured asymptotic bound
for every epsilon strictly above the positive gap `1/2 - (sqrt 2 - 1)`.
This does not address smaller positive epsilons. -/
theorem exists_sidon_for_epsilon_above_gap :
    ∃ (A : Set ℕ), A.Infinite ∧ IsSidon A ∧
      ∀ ε : ℝ, 1 / 2 - (Real.sqrt 2 - 1) < ε →
        (fun N : ℕ => (N : ℝ) ^ (1 / 2 - ε)) =O[atTop]
          (fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ)) := by
  obtain ⟨A, hinf, hsid, hall⟩ := AgentAKLim.exists_sidon_sqrt_two_sub_one_sub_eps
  refine ⟨A, hinf, hsid, ?_⟩
  intro ε hε
  have hδ : 0 < ε - (1 / 2 - (Real.sqrt 2 - 1)) := sub_pos.mpr hε
  have hbound := hall (ε - (1 / 2 - (Real.sqrt 2 - 1))) hδ
  have heq : Real.sqrt 2 - 1 - (ε - (1 / 2 - (Real.sqrt 2 - 1))) = 1 / 2 - ε := by
    ring
  simpa only [heq] using hbound

end AgentAKPartial
