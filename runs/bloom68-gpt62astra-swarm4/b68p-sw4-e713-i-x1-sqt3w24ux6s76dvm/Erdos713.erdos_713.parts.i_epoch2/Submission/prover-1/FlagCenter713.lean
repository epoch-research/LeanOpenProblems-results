import Submission.FlagCenterBounds

/-! # From stationary incompatible mass to one supported dense, injective sample

Penalize a repeated label by the entire bad-pair budget `N²`. The expected
penalized loss is strictly less than `N²`, so a positive-mass outcome beats the
budget. This argument never conditions on injectivity or positive endpoint mass.
-/
set_option warningAsError true

namespace FlagWalk.Complex
open Finset Function
set_option linter.style.openClassical false
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} (C : FlagWalk.Complex G)

/-- A strict upper bound on the mean is attained strictly on the support. -/
theorem exists_centerWeight_pos_lt (l N : ℕ) (f : (Fin N → C.F) → ℝ) (a : ℝ)
    (h : C.centerLaw l N f < a) : ∃ s, 0 < C.centerWeight l s ∧ f s < a := by
  by_contra none
  apply h.not_ge
  calc
    a = C.centerLaw l N (fun _ => a) := (C.centerLaw_const l N a).symm
    _ ≤ _ := by
      apply sum_le_sum; intro s _
      rcases (C.centerWeight_nonneg l s).eq_or_lt with hz | hs
      · simp only [← hz, zero_mul, le_refl]
      · exact mul_le_mul_of_nonneg_left (le_of_not_gt fun lt => none ⟨s,hs,lt⟩) hs.le

private theorem select_avoiding (l N : ℕ) (B : (Fin N → C.F) → ℝ) (E : (Fin N → C.F) → Prop)
    (nn : ∀ s, 0 ≤ B s) (a : ℝ) (h : C.centerLaw l N B * 100 + C.centerProb l N E * a < a) :
    ∃ s, 0 < C.centerWeight l s ∧ ¬ E s ∧ B s * 100 < a := by
  let loss (s : Fin N → C.F) := B s * 100 + (if E s then (1:ℝ) else 0) * a
  have avg : C.centerLaw l N loss < a := by
    dsimp only [loss]
    rw [C.centerLaw_add, C.centerLaw_mul_const, C.centerLaw_mul_const]
    exact h
  obtain ⟨s,pos,cheap⟩ := C.exists_centerWeight_pos_lt l N loss a avg
  by_cases he : E s
  · simp only [loss, if_pos he, one_mul] at cheap; linarith [nn s]
  · exact ⟨s,pos,he,by simpa only [loss, if_neg he, zero_mul, add_zero] using cheap⟩

/-- Flexible first-moment budget. The selected sample has positive mass under
the specified stationary-center experiment, not just the two routing properties. -/
theorem exists_supported_denseSample_of_budget (l M N : ℕ) (p c : ℝ)
    (hl : 0 < l) (hd : C.diffuse p)
    (hmass : (∑ x, ∑ z, if ¬ Compatible C (l+l) M x z then C.pi x * C.powK (l+l) x z else 0) ≤ c)
    (budget : ((N:ℝ) + (N:ℝ)^2*c)*100 + (2*(N:ℝ)^2*p)*(N:ℝ)^2 < (N:ℝ)^2) :
    ∃ s : Fin N → C.F, 0 < C.centerWeight l s ∧ Injective (labels C s) ∧
      100 * badPairs C (l+l) M s ≤ N*N := by
  have loss := add_le_add
    (mul_le_mul_of_nonneg_right (C.centerLaw_badPairs_le l M N c hmass) (by norm_num : (0:ℝ) ≤ 100))
    (mul_le_mul_of_nonneg_right (C.centerProb_repeat_le l N hl hd) (sq_nonneg (N:ℝ)))
  obtain ⟨s,pos,inj,cheap⟩ := C.select_avoiding l N _ _ (fun _ => Nat.cast_nonneg _) _ (loss.trans_lt budget)
  refine ⟨s,pos,not_not.mp inj,?_⟩
  have real : 100 * (badPairs C (l+l) M s : ℝ) ≤ (N:ℝ)*(N:ℝ) := by
    simpa only [sq, mul_comm] using cheap.le
  exact_mod_cast real

private theorem center_budget_of_constants (N : ℕ) (p c : ℝ) (hN : 1000 ≤ N)
    (hc : c ≤ 1/1000) (hsmall : 2*(N:ℝ)^2*p < 1/8) :
    ((N:ℝ) + (N:ℝ)^2*c)*100 + (2*(N:ℝ)^2*p)*(N:ℝ)^2 < (N:ℝ)^2 := by
  have large : (1000:ℝ) ≤ N := by exact_mod_cast hN
  have pos : 0 < (N:ℝ) := by linarith
  have sqpos : 0 < (N:ℝ)^2 := sq_pos_of_pos pos
  have diag := mul_le_mul_of_nonneg_left large pos.le
  have off := mul_le_mul_of_nonneg_left hc sqpos.le
  have rep := mul_lt_mul_of_pos_right hsmall sqpos
  nlinarith only [diag, off, rep, sqpos]

/-- The concrete f50 probability-to-sample interface: a single sample satisfies
both routing premises with the original ordered, diagonal-inclusive `badPairs`. -/
theorem exists_denseSample_of_incompatible_mass (l M N : ℕ) (p c : ℝ)
    (hl : 0 < l) (hd : C.diffuse p)
    (hmass : (∑ x, ∑ z, if ¬ Compatible C (l+l) M x z then C.pi x * C.powK (l+l) x z else 0) ≤ c)
    (hN : 1000 ≤ N) (hc : c ≤ 1/1000) (hsmall : 2*(N : ℝ)^2*p < 1/8) :
    ∃ sample : Fin N → C.F, Injective (labels C sample) ∧
      100 * badPairs C (l+l) M sample ≤ N*N := by
  obtain ⟨s,_,ok⟩ := C.exists_supported_denseSample_of_budget l M N p c hl hd hmass
    (center_budget_of_constants N p c hN hc hsmall)
  exact ⟨s,ok⟩

end FlagWalk.Complex
