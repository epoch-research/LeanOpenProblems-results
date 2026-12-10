import Submission.D713PackExtractCost
import Submission.D713BookUpper

/-! Bootstrap a coarse hereditary estimate and then remove the books at
arbitrarily small absolute cost. Neither estimate assumes a power-law profile. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack
open Finset SimpleGraph Filter Extract
open scoped Classical
noncomputable section

private theorem absorb {M B b : ℝ} (h : M ≤ 2*(b+1)+(1/4)*(1+M))
    (hb : 4*(b+1)+1 ≤ B) (hm : B < M) (h₀ : 0 ≤ b) : False := by linarith

/-- If the current order exceeds the proposed coarse coefficient, use its
own normalized volume as a temporary budget. Proper suborders obey the
inductive bound. The relative removal estimate absorbs its own budget term. -/
theorem coarse_of_noDeck (nd : NoDeck) : ∃ B : ℝ, 0 < B ∧ ∀ n (G : SimpleGraph (Fin n)),
    (Gadget.H len).Free G → volume G ≤ B*scale n := by
  have ub := upperBook (k := kk) (Nat.zero_lt_succ _) 1 (by norm_num)
  obtain ⟨N,large⟩ := eventually_atTop.mp ((relative_cost nd (by norm_num : 0 < (1/4:ℝ))).and ub)
  let B := max ((N:ℝ)+1) (4*(bkCoeff kk + 1)+1)
  have hN : (N:ℝ)+1 ≤ B := le_max_left ..
  have hC : 4*(bkCoeff kk+1)+1 ≤ B := le_max_right ..
  have hB : 0 < B := (by positivity : 0 < (N:ℝ)+1).trans_le hN
  refine ⟨B,hB,?_⟩
  intro n; induction n using Nat.strong_induction_on with | h n ih =>
    intro G free
    by_cases sn : (n:ℝ) ≤ B
    · exact (trivial_volume G).trans (mul_le_mul_of_nonneg_right sn (by unfold scale; positivity))
    have hn' : 0 < (n:ℝ) := hB.trans (lt_of_not_ge sn)
    have hn : 0 < n := by exact_mod_cast hn'
    have past : N ≤ n := by exact_mod_cast (show (N:ℝ) ≤ n by linarith only [hN,sn])
    have hs := scale_pos hn
    by_contra! above
    let M := volume G / scale n
    have bM : B < M := (lt_div_iff₀ hs).mpr above
    have hm : M * scale n = volume G := div_mul_cancel₀ _ hs.ne'
    have bud := budget_of_proper free hm.symm.le fun m hlt K kfree ↦
      (ih m hlt K kfree).trans (mul_le_mul_of_nonneg_right bM.le (by unfold scale; positivity))
    obtain ⟨K,_,kf,loss⟩ := (large n past).1 G free M (hB.trans bM).le bud
    have hk := (large n past).2 K kf
    rw [score_eq] at hk
    have bound : volume K ≤ (2*(bkCoeff kk+1))*scale n := by
      rw [volume_eq,mul_assoc]; exact mul_le_mul_of_nonneg_left ((div_lt_iff₀ hs).mp hk).le (by norm_num)
    have ineff : M ≤ 2*(bkCoeff kk+1)+(1/4)*(1+M) := by
      apply le_of_mul_le_mul_right (a := scale n) _ hs
      rw [hm,add_mul]; exact loss.trans (add_le_add bound le_rfl)
    have coeff : 0 ≤ bkCoeff kk := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
    exact absorb ineff hC bM coeff

/-- A regular-deck obstruction suffices for unconditional, square-scale
book removal in every forbidden-gadget-free host. -/
theorem transfer_of_noDeck (nd : NoDeck) : Transfer (Gadget.H len) kk := by
  obtain ⟨B,hB,all⟩ := coarse_of_noDeck nd
  intro ε hε
  let η := ε/(1+B)
  have denom : 0 < 1+B := by linarith
  have hη : 0 < η := div_pos hε denom
  filter_upwards [relative_cost nd hη,eventually_gt_atTop (0:ℕ)] with n clean hn
  intro G free
  have bud := budget_of_proper free (all n G free) fun m _ ↦ all m
  obtain ⟨K,le,kf,loss⟩ := clean G free B hB.le bud
  have he : η*(1+B) = ε := div_mul_cancel₀ _ denom.ne'
  rw [he,volume_eq,volume_eq] at loss
  refine ⟨K,le,kf,?_⟩
  rw [score_eq,score_eq,div_le_iff₀ (scale_pos hn),add_mul,div_mul_cancel₀ _ (scale_pos hn).ne']
  linarith only [loss,mul_nonneg hε.le (scale_pos hn).le]

end
end D713.Pack
