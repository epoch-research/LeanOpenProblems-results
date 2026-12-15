import Submission.GPY.ZetaEulerSeries
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# An explicit complex Euler-summation approximation for zeta

For every `Re s > 0`, away from the pole, we express `ζ(s)` as a finite
Dirichlet polynomial, a pole term, and an absolutely convergent tail.  The
error is bounded by `‖s‖ M^(-Re s) / Re s` for every integer `M ≥ 1`.
This is unconditional and contains no prime-distribution hypothesis.
-/

open Complex Real Set Filter MeasureTheory Finset
open scoped Topology BigOperators
set_option maxHeartbeats 10000000
namespace GPY.ZetaEulerApprox
open GPY.ZetaEulerTerm GPY.ZetaEulerSeries

/-- Integral-test estimate for the tail of a real p-series. -/
theorem rpow_tail_le (M : ℕ) (hM : 1 ≤ M) (σ : ℝ) (hσ : 0 < σ) :
    (∑' n : ℕ, (((n + M + 1 : ℕ) : ℝ) ^ (-σ - 1))) ≤
      (M : ℝ) ^ (-σ) / σ := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-σ - 1)) (Set.Ici (M : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (hM0.trans_le hx) hxy (by linarith)
  have hi : IntegrableOn (fun x : ℝ => x ^ (-σ - 1)) (Set.Ioi (M : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hM0
  have hn : ∀ x ∈ Set.Ioi (M : ℝ), 0 ≤ x ^ (-σ - 1) := by
    intro x hx
    have hx' : (M : ℝ) < x := hx
    exact Real.rpow_nonneg (by linarith) _
  have h := hanti.tsum_comp_add_le_integral M hi hn
  rw [integral_Ioi_rpow_of_lt (by linarith) hM0] at h
  have hexp : -σ - 1 + 1 = -σ := by ring
  rw [hexp] at h
  convert h using 1 <;> ring

/-- Exact finite Dirichlet polynomial plus pole and tail. -/
theorem zeta_eq_partial_add_tail (s : ℂ) (hs : 0 < s.re) (hs1 : s ≠ 1) (M : ℕ) :
    riemannZeta s =
      (∑ n ∈ Finset.range M, ((n + 1 : ℕ) : ℂ) ^ (-s)) +
        ((M + 1 : ℕ) : ℂ) ^ (1 - s) / (s - 1) +
        (∑' n : ℕ, eulerTerm (n + M) s) / (s - 1) := by
  have hsum := (summable_eulerTerm s hs).sum_add_tsum_nat_add M
  rw [sum_eulerTerm] at hsum
  have hseries : (∑' n : ℕ, eulerTerm n s) = riemannZeta₁ s - 1 :=
    eulerSeries_eq_zeta s hs
  rw [hseries] at hsum
  have hζ := riemannZeta_eq_inv_sub_mul hs1
  have hs0 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [hζ]
  field_simp
  linear_combination -hsum

/-- Quantitative Euler-summation error, with an explicit power-saving in
the truncation length. -/
theorem norm_zeta_sub_partial_le (s : ℂ) (hs : 0 < s.re) (hs1 : s ≠ 1)
    (M : ℕ) (hM : 1 ≤ M) :
    ‖riemannZeta s - ((∑ n ∈ Finset.range M, ((n + 1 : ℕ) : ℂ) ^ (-s)) +
      ((M + 1 : ℕ) : ℂ) ^ (1 - s) / (s - 1))‖ ≤
      ‖s‖ * (M : ℝ) ^ (-s.re) / s.re := by
  have hst : Summable (fun n : ℕ => eulerTerm (n + M) s) :=
    (summable_nat_add_iff M).mpr (summable_eulerTerm s hs)
  have hP : Summable (fun n : ℕ => (((n + M + 1 : ℕ) : ℝ) ^ (-s.re - 1))) := by
    have h := (summable_nat_add_iff (M + 1)).mpr
      (Real.summable_nat_rpow.mpr (show -s.re - 1 < -1 by linarith))
    simpa only [add_assoc] using h
  have hmajor : (∑' n : ℕ, ‖eulerTerm (n + M) s‖) ≤
      (‖s - 1‖ * ‖s‖) * (∑' n : ℕ, (((n + M + 1 : ℕ) : ℝ) ^ (-s.re - 1))) := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun n => norm_eulerTerm_le (n + M) s hs)
      hst.norm (hP.mul_left _)
  have htail := rpow_tail_le M hM s.re hs
  have hnorm : 0 < ‖s - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs1)
  rw [zeta_eq_partial_add_tail s hs hs1 M]
  have heq : (∑ n ∈ Finset.range M, ((n + 1 : ℕ) : ℂ) ^ (-s)) +
        ((M + 1 : ℕ) : ℂ) ^ (1 - s) / (s - 1) +
        (∑' n : ℕ, eulerTerm (n + M) s) / (s - 1) -
        ((∑ n ∈ Finset.range M, ((n + 1 : ℕ) : ℂ) ^ (-s)) +
          ((M + 1 : ℕ) : ℂ) ^ (1 - s) / (s - 1)) =
      (∑' n : ℕ, eulerTerm (n + M) s) / (s - 1) := by ring
  rw [heq, norm_div]
  calc
    _ ≤ ((‖s - 1‖ * ‖s‖) *
        (∑' n : ℕ, (((n + M + 1 : ℕ) : ℝ) ^ (-s.re - 1)))) / ‖s - 1‖ :=
      div_le_div_of_nonneg_right ((norm_tsum_le_tsum_norm hst.norm).trans hmajor) hnorm.le
    _ ≤ ((‖s - 1‖ * ‖s‖) * ((M : ℝ) ^ (-s.re) / s.re)) / ‖s - 1‖ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htail (by positivity)) hnorm.le
    _ = _ := by field_simp

#print axioms rpow_tail_le
#print axioms zeta_eq_partial_add_tail
#print axioms norm_zeta_sub_partial_le
end GPY.ZetaEulerApprox
