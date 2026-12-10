import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# A weak monotone Tauberian consequence

Convergence of the normalized error integral rules out flat intervals of any
fixed positive logarithmic length. This is enough for relative prime gaps;
no full prime-counting asymptotic is needed.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Erdos241.PrimeDistribution

lemma intervalIntegrable_of_locallyIntegrable {g : ℝ → ℝ}
    (hg : LocallyIntegrable g volume) (a b : ℝ) : IntervalIntegrable g volume a b := by
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hg.integrableOn_isCompact isCompact_Icc)
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hba).mpr
      (hg.integrableOn_isCompact isCompact_Icc)).symm

/-- Convergence of the normalized error integral rules out fixed-length flat
intervals on the logarithmic scale. This weaker consequence of the monotone
Tauberian argument is enough for relative prime gaps. -/
lemma eventually_strict_growth_of_integral {A : ℝ → ℝ} (hA : Monotone A) {l : ℝ}
    (hInt : ∀ a b : ℝ,
      IntervalIntegrable (fun t => Real.exp (-t) * A (Real.exp t) - 1) volume a b)
    (hlim : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T,
      Real.exp (-t) * A (Real.exp t) - 1) atTop (𝓝 l))
    {d : ℝ} (hd : 0 < d) :
    ∀ᶠ T : ℝ in atTop, A (Real.exp T) < A (Real.exp (T + 2 * d)) := by
  let g : ℝ → ℝ := fun t => Real.exp (-t) * A (Real.exp t) - 1
  have hJ : Tendsto (fun T : ℝ => ∫ t in T..T+d, g t) atTop (𝓝 0) := by
    have h := (hlim.comp (tendsto_atTop_add_const_right atTop d tendsto_id)).sub hlim
    simp only [sub_self] at h
    apply h.congr'
    filter_upwards with T
    have hi := intervalIntegral.integral_add_adjacent_intervals (hInt 0 T) (hInt T (T+d))
    dsimp only [Function.comp_apply, id_eq]
    dsimp only [g]
    linarith
  have hK := hJ.comp (tendsto_atTop_add_const_right atTop d tendsto_id)
  have hE := (hK.add_const d).sub ((hJ.add_const d).const_mul (Real.exp (-d)))
  have he : Real.exp (-d) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd)
  have hpos : 0 < (0 + d) - Real.exp (-d) * (0 + d) := by
    nlinarith
  filter_upwards [hE.eventually (lt_mem_nhds hpos)] with T hT
  by_contra hbad
  have hbad' : A (Real.exp (T + 2*d)) ≤ A (Real.exp T) := le_of_not_gt hbad
  have hflat (u : ℝ) (hu : u ∈ Icc T (T + 2*d)) : A (Real.exp u) = A (Real.exp T) := by
    apply le_antisymm
    · exact (hA (Real.exp_le_exp.mpr hu.2)).trans hbad'
    · exact hA (Real.exp_le_exp.mpr hu.1)
  have heq (u : ℝ) (hu : u ∈ uIcc T (T+d)) :
      g (u+d) + 1 = Real.exp (-d) * (g u + 1) := by
    have hu' : u ∈ Icc T (T+d) := by simpa [uIcc_of_le (by linarith : T ≤ T+d)] using hu
    have h₁ := hflat u ⟨hu'.1, by linarith [hu'.2]⟩
    have h₂ := hflat (u+d) ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
    dsimp only [g]
    rw [h₁, h₂]
    simp only [sub_add_cancel, neg_add, Real.exp_add]
    ring
  have hEq : (∫ u in T..T+d, (g (u+d) + 1)) =
      Real.exp (-d) * ∫ u in T..T+d, (g u + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr heq
  rw [intervalIntegral.integral_comp_add_right (fun u => g u + 1) d,
    intervalIntegral.integral_add (hInt _ _) intervalIntegrable_const,
    intervalIntegral.integral_add (hInt _ _) intervalIntegrable_const] at hEq
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, add_sub_cancel_left] at hEq
  change 0 < ((∫ t in T+d..(T+d)+d, g t) + d) -
    Real.exp (-d) * ((∫ t in T..T+d, g t) + d) at hT
  linarith

end Erdos241.PrimeDistribution
