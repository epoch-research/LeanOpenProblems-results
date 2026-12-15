import Submission.GPY.ZetaEulerTerm
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Convex

/-!
# The complex Euler-summation series for zeta

The pole-cleared Euler remainders converge locally uniformly on the open
right half-plane.  On `Re s > 1` they telescope to `(s-1)ζ(s)-1`, and the
identity theorem extends that formula throughout `Re s > 0`.  This file
uses no prime number theorem or zero-free region.
-/

open Complex Real Set Filter Finset
open scoped Topology BigOperators
set_option maxHeartbeats 10000000
namespace GPY.ZetaEulerSeries
open GPY.ZetaEulerTerm

/-- Sum of all pole-cleared Euler-summation remainders. -/
noncomputable def eulerSeries (s : ℂ) : ℂ := ∑' n : ℕ, eulerTerm n s

/-- Each term is entire, including at the zeta pole. -/
theorem differentiable_eulerTerm (n : ℕ) : Differentiable ℂ (eulerTerm n) := by
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hn2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
  have h1 : Differentiable ℂ (fun s : ℂ => ((n + 1 : ℕ) : ℂ) ^ (-s)) :=
    differentiable_id.neg.const_cpow (Or.inl hn1)
  have h2 : Differentiable ℂ (fun s : ℂ => ((n + 2 : ℕ) : ℂ) ^ (1 - s)) :=
    (differentiable_const 1).sub differentiable_id |>.const_cpow (Or.inl hn2)
  have h3 : Differentiable ℂ (fun s : ℂ => ((n + 1 : ℕ) : ℂ) ^ (1 - s)) :=
    (differentiable_const 1).sub differentiable_id |>.const_cpow (Or.inl hn1)
  exact ((differentiable_id.sub (differentiable_const 1)).mul h1 |>.add h2).sub h3

/-- Absolute convergence on the open right half-plane. -/
theorem summable_eulerTerm (s : ℂ) (hs : 0 < s.re) :
    Summable (fun n : ℕ => eulerTerm n s) := by
  have hp : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (-s.re - 1))) := by
    exact (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-s.re - 1)) 1).mpr
      (Real.summable_nat_rpow.mpr (by linarith))
  exact (hp.mul_left (‖s - 1‖ * ‖s‖)).of_norm_bounded (fun n => norm_eulerTerm_le n s hs)

/-- The remainder series is holomorphic for `Re s > 0`. -/
theorem differentiableOn_eulerSeries :
    DifferentiableOn ℂ eulerSeries {s : ℂ | 0 < s.re} := by
  intro z hz
  change 0 < z.re at hz
  let r : ℝ := z.re / 2
  let C : ℝ := (‖z‖ + r + 1) ^ 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmajor : Summable (fun n : ℕ => C * (((n + 1 : ℕ) : ℝ) ^ (-z.re / 2 - 1))) := by
    exact ((summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-z.re / 2 - 1)) 1).mpr
      (Real.summable_nat_rpow.mpr (by linarith))).mul_left C
  have hloc : DifferentiableOn ℂ (fun w : ℂ => ∑' n : ℕ, eulerTerm n w) (Metric.ball z r) := by
    apply Complex.differentiableOn_tsum_of_summable_norm hmajor
      (fun n => (differentiable_eulerTerm n).differentiableOn) Metric.isOpen_ball
    intro n w hw
    have hw' : ‖w - z‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
    have hre := Complex.abs_re_le_norm (w - z)
    have hwre : z.re / 2 ≤ w.re := by
      simp only [sub_re] at hre
      dsimp [r] at hw'
      have := (abs_le.mp hre).1
      linarith
    have hwp : 0 < w.re := by linarith
    have hwn : ‖w‖ ≤ ‖z‖ + r := by
      have h := norm_add_le (w - z) z
      have he : w - z + z = w := by ring
      rw [he] at h
      linarith
    have hwm : ‖w - 1‖ ≤ ‖z‖ + r + 1 := by
      have h := norm_sub_le w (1 : ℂ)
      simp only [norm_one] at h
      linarith
    have hwb : ‖w‖ ≤ ‖z‖ + r + 1 := by linarith
    have hB : 0 ≤ ‖z‖ + r + 1 := by positivity
    have hp : (((n + 1 : ℕ) : ℝ) ^ (-w.re - 1)) ≤
        (((n + 1 : ℕ) : ℝ) ^ (-z.re / 2 - 1)) := by
      apply Real.rpow_le_rpow_of_exponent_le
      · exact_mod_cast (by omega : 1 ≤ n + 1)
      · linarith
    have hm : ‖w - 1‖ * ‖w‖ ≤ C := by
      dsimp [C]
      nlinarith [norm_nonneg w, norm_nonneg (w - 1)]
    calc
      ‖eulerTerm n w‖ ≤ ‖w - 1‖ * ‖w‖ *
          (((n + 1 : ℕ) : ℝ) ^ (-w.re - 1)) := norm_eulerTerm_le n w hwp
      _ ≤ C * (((n + 1 : ℕ) : ℝ) ^ (-z.re / 2 - 1)) := by
        exact mul_le_mul hm hp (Real.rpow_nonneg (by positivity) _) hC
  apply (hloc.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableWithinAt

/-- Exact finite telescoping identity. -/
theorem sum_eulerTerm (s : ℂ) (M : ℕ) :
    (∑ n ∈ Finset.range M, eulerTerm n s) =
      (s - 1) * (∑ n ∈ Finset.range M, ((n + 1 : ℕ) : ℂ) ^ (-s)) +
        ((M + 1 : ℕ) : ℂ) ^ (1 - s) - 1 := by
  induction M with
  | zero => simp
  | succ M hM =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hM]
    unfold eulerTerm
    have ha : M + 1 + 1 = M + 2 := by omega
    rw [ha]
    ring

/-- The terminal power in the telescoping formula vanishes for `Re s > 1`. -/
theorem tendsto_terminal_cpow (s : ℂ) (hs : 1 < s.re) :
    Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun M : ℕ => (((M + 1 : ℕ) : ℝ) ^ (-(s.re - 1)))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith) |>.comp
      ((tendsto_natCast_atTop_atTop : Tendsto (fun M : ℕ => (M : ℝ)) atTop atTop).comp
        (tendsto_add_atTop_nat 1))
  apply ht.congr'
  filter_upwards [] with M
  have hp : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp]
  simp only [sub_re, one_re]
  congr 1
  ring

/-- In the absolutely convergent half-plane, the Euler remainder series
is the pole-cleared zeta function minus one. -/
theorem eulerSeries_eq_zeta_of_one_lt (s : ℂ) (hs : 1 < s.re) :
    eulerSeries s = riemannZeta₁ s - 1 := by
  have he := (summable_eulerTerm s (by linarith)).hasSum.tendsto_sum_nat
  have hp : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
    have h := (Complex.summable_one_div_nat_cpow.mpr hs)
    have h' := (summable_nat_add_iff 1).mpr h
    apply h'.congr
    intro n
    rw [one_div, ← Complex.cpow_neg]
  have hz : (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-s)) = riemannZeta s := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    apply tsum_congr
    intro n
    rw [one_div, ← Complex.cpow_neg]
    push_cast
    rfl
  have hsum := hp.hasSum.tendsto_sum_nat
  have ht := tendsto_terminal_cpow s hs
  have hlim : Tendsto (fun M : ℕ => (s - 1) *
      (∑ n ∈ Finset.range M, ((n + 1 : ℕ) : ℂ) ^ (-s)) +
      ((M + 1 : ℕ) : ℂ) ^ (1 - s) - 1) atTop
      (𝓝 ((s - 1) * riemannZeta s - 1)) := by
    simpa only [hz, add_zero] using
      (((tendsto_const_nhds.mul hsum).add ht).sub
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1)))
  have hlim' : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, eulerTerm n s) atTop
      (𝓝 ((s - 1) * riemannZeta s - 1)) := by
    apply hlim.congr'
    filter_upwards [] with M
    rw [sum_eulerTerm]
  have hs1 : s ≠ 1 := by intro h; subst s; simp at hs
  have hZ : (s - 1) * riemannZeta s = riemannZeta₁ s := by
    rw [riemannZeta_eq_inv_sub_mul hs1]
    have hs0 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp
  have heq := tendsto_nhds_unique he hlim'
  change eulerSeries s = _ at heq
  simpa only [hZ] using heq

/-- Euler summation represents the entire pole-cleared zeta function on
the whole open right half-plane. -/
theorem eulerSeries_eq_zeta (s : ℂ) (hs : 0 < s.re) :
    eulerSeries s = riemannZeta₁ s - 1 := by
  let U : Set ℂ := {s : ℂ | 0 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hf : AnalyticOnNhd ℂ eulerSeries U := differentiableOn_eulerSeries.analyticOnNhd hU
  have hg : AnalyticOnNhd ℂ (fun s : ℂ => riemannZeta₁ s - 1) U :=
    (differentiable_riemannZeta₁.sub (differentiable_const 1)).differentiableOn.analyticOnNhd hU
  have hconn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have htwo : (2 : ℂ) ∈ U := by norm_num [U]
  have hevent : eulerSeries =ᶠ[𝓝 (2 : ℂ)] (fun s : ℂ => riemannZeta₁ s - 1) := by
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have ht : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by norm_num
    filter_upwards [hopen.mem_nhds ht] with w hw
    exact eulerSeries_eq_zeta_of_one_lt w hw
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hconn htwo hevent hs

#print axioms differentiable_eulerTerm
#print axioms summable_eulerTerm
#print axioms differentiableOn_eulerSeries
#print axioms sum_eulerTerm
#print axioms tendsto_terminal_cpow
#print axioms eulerSeries_eq_zeta_of_one_lt
#print axioms eulerSeries_eq_zeta
end GPY.ZetaEulerSeries
