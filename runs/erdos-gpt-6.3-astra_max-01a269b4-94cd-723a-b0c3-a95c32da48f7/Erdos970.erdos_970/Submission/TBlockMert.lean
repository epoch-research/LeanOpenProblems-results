import Submission.TDef

/-!
# Removing the logarithmic prime weight on a dyadic block

`MonoMert` estimates a sum weighted by `log p / p`. To estimate a sum
weighted by `1 / p` instead we want to test against `A v / v`, which need
not be monotone even for nonnegative increasing `A`. On a dyadic interval
it is a difference of two such monotone functions of controlled size.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Tree.BlockAux
open Real Set Finset

lemma dyadic_mert (hm : MonoMert) :
    ∃ M : ℝ, 0 < M ∧ ∀ u : ℝ, 0 < u → ∀ A : ℝ → ℝ,
      ContinuousOn A (Icc (u/2) u) → MonotoneOn A (Icc (u/2) u) → 0 ≤ A (u/2) →
      |(∑ p ∈ pr (exp (u/2)) (exp u), A (log p) / p) -
        (∫ v in (u/2)..u, A v / v)| ≤ M * A u / u := by
  obtain ⟨C, hC, hM⟩ := hm
  refine ⟨3*C, by linarith, ?_⟩
  intro u hu A hAc hAm hA0
  have ha := half_pos hu
  have hau := half_le_self hu.le
  have hAn (v : ℝ) (hv : v ∈ Icc (u/2) u) : 0 ≤ A v :=
    hA0.trans (hAm (left_mem_Icc.mpr hau) hv hv.1)
  -- In the second term both factors are nonnegative and increasing.
  let F := fun v : ℝ ↦ A v / (u/2)
  let G := fun v : ℝ ↦ A v * (1/(u/2) - 1/v)
  have hFG (v : ℝ) : F v - G v = A v / v := by dsimp [F, G]; ring
  have hFc : ContinuousOn F (Icc (u/2) u) := hAc.div_const _
  have hFm : MonotoneOn F (Icc (u/2) u) :=
    fun _ hx _ hy hxy ↦ div_le_div_of_nonneg_right (hAm hx hy hxy) ha.le
  have hGc : ContinuousOn G (Icc (u/2) u) := by
    have hr : ContinuousOn (fun v : ℝ ↦ 1/v) (Icc (u/2) u) :=
      continuousOn_const.div (continuousOn_id' _) (fun _ hv ↦ (ha.trans_le hv.1).ne')
    exact hAc.mul (continuousOn_const.sub hr)
  have hGm : MonotoneOn G (Icc (u/2) u) := by
    intro x hx y hy hxy
    exact mul_le_mul (hAm hx hy hxy)
      (sub_le_sub_left (div_le_div_of_nonneg_left zero_le_one (ha.trans_le hx.1) hxy) _)
      (sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one ha hx.1)) (hAn y hy)
  have hF := hM _ _ ha.le hau F hFc hFm (div_nonneg hA0 ha.le)
  have hG := hM _ _ ha.le hau G hGc hGm (by simp [G])
  -- Cancel the logarithmic factor at each prime, then subtract the two
  -- quadrature formulas. The sum of their endpoint factors is `3*A u/u`.
  have hsum : (∑ p ∈ pr (exp (u/2)) (exp u), A (log p) / p) =
      (∑ p ∈ pr (exp (u/2)) (exp u), log p / (p : ℝ) * F (log p)) -
      (∑ p ∈ pr (exp (u/2)) (exp u), log p / (p : ℝ) * G (log p)) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro p hp
    have hlog : 0 < log p := log_pos (by exact_mod_cast (mem_pr.mp hp).1.one_lt)
    rw [← mul_sub, hFG]
    field_simp
  have hint : (∫ v in (u/2)..u, A v / v) =
      (∫ v in (u/2)..u, F v) - (∫ v in (u/2)..u, G v) := by
    rw [← intervalIntegral.integral_sub (hFc.intervalIntegrable_of_Icc hau)
      (hGc.intervalIntegrable_of_Icc hau)]
    exact intervalIntegral.integral_congr (fun v _ ↦ (hFG v).symm)
  rw [hsum, hint, sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add hF hG).trans ?_)
  apply le_of_eq
  dsimp [F, G]
  ring

end E970.Tree.BlockAux
