import Submission.RootMean.SmallDivisorMean
import Submission.MiddleReduction
import Submission.RootMean.QuadraticError

/-!
# Erdős 975 for all irreducible, eventually positive integer quadratics

The balanced-window pairing error is `O_f(X)` and therefore disappears after
division by `X log X`. The full divisor mean is twice the positive small-divisor
mean, equivalently twice the logarithmic congruence-root mean.

This proves the degree-two case only. No assertion about the full divisor mean
in degree at least three is made, and `Submission.Spec` is not imported.
-/

set_option autoImplicit false

open Polynomial Filter Finset Asymptotics
open scoped Topology

namespace RootMean975

/-- A linear error disappears on the `x log x` scale. -/
lemma tendsto_div_mul_log_zero_of_isBigO_id {e : ℝ → ℝ}
    (he : e =O[atTop] (fun x : ℝ => x)) :
    Tendsto (fun x : ℝ => e x / (x * Real.log x)) atTop (𝓝 0) := by
  obtain ⟨D, hD⟩ := he.bound
  have ht : Tendsto (fun x : ℝ => D / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  apply squeeze_zero_norm' ?_ ht
  filter_upwards [hD, eventually_gt_atTop (1 : ℝ)] with x hxD hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hl : 0 < Real.log x := Real.log_pos hx
  have hb : |e x| ≤ D * x := by
    simpa only [Real.norm_eq_abs, abs_of_pos hx0] using hxD
  calc
    ‖e x / (x * Real.log x)‖ = |e x| / (x * Real.log x) := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hx0 hl)]
    _ ≤ (D * x) / (x * Real.log x) :=
      div_le_div_of_nonneg_right hb (mul_pos hx0 hl).le
    _ = D / Real.log x := by field_simp

/-- The normalized pairing discrepancy vanishes for every irreducible,
eventually positive integer quadratic. -/
theorem quadratic_pairing_normalized_error (f : ℤ[X]) (hd : f.natDegree = 2)
    (hf : Irreducible f) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    Tendsto (fun x : ℝ =>
      (Linear975.S f x - 2 * MiddleReduction975.smallSum f x) / (x * Real.log x))
      atTop (𝓝 0) :=
  tendsto_div_mul_log_zero_of_isBigO_id (quadratic_pairing_error_isBigO f hd hf hpos)

/-- Transfer a small-divisor mean to the full quadratic mean, retaining the
constant. The only analytic hypothesis here is a linear root-count bound. -/
theorem tendsto_quadratic_S_of_smallSum (f : ℤ[X]) (hd : f.natDegree = 2)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n)
    (hO : (fun x : ℝ => ∑ d ∈ Icc 1 ⌊x⌋₊, (rho f d : ℝ)) =O[atTop]
      (fun x : ℝ => x)) {κ : ℝ}
    (hsmall : Tendsto (fun x : ℝ => MiddleReduction975.smallSum f x / (x * Real.log x))
      atTop (𝓝 κ)) :
    Tendsto (fun x : ℝ => Linear975.S f x / (x * Real.log x))
      atTop (𝓝 (2 * κ)) := by
  have herr := tendsto_div_mul_log_zero_of_isBigO_id
    (quadratic_pairing_error_isBigO_of_root_bound f hd hpos hO)
  have ht := (hsmall.const_mul 2).add herr
  simp only [add_zero] at ht
  apply ht.congr
  intro x
  ring

/-- The quadratic divisor mean is twice the logarithmic root mean. -/
theorem tendsto_quadratic_S_of_root_means (f : ℤ[X]) (hd : f.natDegree = 2)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n)
    (hO : (fun x : ℝ => ∑ d ∈ Icc 1 ⌊x⌋₊, (rho f d : ℝ)) =O[atTop]
      (fun x : ℝ => x)) {κ : ℝ}
    (hlog : Tendsto (fun x : ℝ =>
      (∑ d ∈ Icc 1 ⌊x⌋₊, (rho f d : ℝ) / (d : ℝ)) / Real.log x)
      atTop (𝓝 κ)) :
    Tendsto (fun x : ℝ => Linear975.S f x / (x * Real.log x))
      atTop (𝓝 (2 * κ)) :=
  tendsto_quadratic_S_of_smallSum f hd hpos hO
    (tendsto_smallSum_of_root_means f hpos hO hlog)

/-- A common positive constant for the small-divisor mean and half the full
quadratic divisor mean. All analytic inputs are discharged. -/
theorem exists_pos_quadratic_means (f : ℤ[X]) (hd : f.natDegree = 2)
    (hf : Irreducible f) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ κ > (0 : ℝ),
      Tendsto (fun x : ℝ => MiddleReduction975.smallSum f x / (x * Real.log x))
        atTop (𝓝 κ) ∧
      Tendsto (fun x : ℝ => Linear975.S f x / (x * Real.log x))
        atTop (𝓝 (2 * κ)) := by
  obtain ⟨κ, hκ, hO, hlog⟩ := rootMeanInput_of_irreducible hf (by omega)
  have hsmall := tendsto_smallSum_of_root_means f hpos hO hlog
  exact ⟨κ, hκ, hsmall, tendsto_quadratic_S_of_smallSum f hd hpos hO hsmall⟩

/-- Erdős 975 in degree two, for every irreducible integer polynomial with
positive values eventually. No monicity, sign restriction on the lower
coefficients, or extra analytic hypothesis is imposed. -/
theorem erdos_975_degree_two (f : ℤ[X]) (hd : f.natDegree = 2)
    (hf : Irreducible f) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ c > (0 : ℝ),
      Tendsto (fun x : ℝ => Linear975.S f x / (x * Real.log x)) atTop (𝓝 c) := by
  obtain ⟨κ, hκ, _, hfull⟩ := exists_pos_quadratic_means f hd hf hpos
  exact ⟨2 * κ, by positivity, hfull⟩

end RootMean975
