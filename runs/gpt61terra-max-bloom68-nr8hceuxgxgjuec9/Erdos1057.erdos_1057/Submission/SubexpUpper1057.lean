import Submission.StrongUpper1057
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A subexponential upper bound for Carmichael counting

The elementary split in `StrongUpper1057` and the harmonic-number estimate
suffice for a square-root-logarithmic saving.  This is an unconditional upper
bound, not a resolution of Erdős Problem 1057.
-/

open Nat Real Filter Set Finset
open scoped Topology BigOperators

namespace Erdos1057SubexpUpper

/-- The sum of prime reciprocals below `y` is bounded by the full harmonic sum. -/
theorem prime_reciprocal_sum_le (y : ℕ) :
    (∑ p ∈ Nat.primesBelow y, (p : ℝ)⁻¹) ≤ 1 + Real.log y := by
  calc
    (∑ p ∈ Nat.primesBelow y, (p : ℝ)⁻¹) ≤
        ∑ n ∈ Finset.Icc 1 y, (n : ℝ)⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesBelow hp).one_le,
          (Nat.lt_of_mem_primesBelow hp).le⟩
      · intro n hn hnot
        positivity
    _ = (harmonic y : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ 1 + Real.log y := harmonic_le_one_add_log y

/-- A finite Euler-product estimate with a variable Rankin exponent. -/
theorem weighted_product_le (y : ℕ) (a B : ℝ) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hyB : (y : ℝ) ^ a ≤ B) :
    (∏ p ∈ Nat.primesBelow y, (1 + (p : ℝ) ^ (-(1 - a)))) ≤
      Real.exp (B * (1 + Real.log y)) := by
  have hpoint : ∀ p ∈ Nat.primesBelow y,
      (p : ℝ) ^ (-(1 - a)) ≤ B * (p : ℝ)⁻¹ := by
    intro p hp
    have hp0 : 0 < (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primesBelow hp).pos
    have hpy : (p : ℝ) ≤ y := by
      exact_mod_cast (Nat.lt_of_mem_primesBelow hp).le
    have hpB : (p : ℝ) ^ a ≤ B :=
      (Real.rpow_le_rpow hp0.le hpy ha).trans hyB
    calc
      (p : ℝ) ^ (-(1 - a)) = (p : ℝ) ^ a * (p : ℝ)⁻¹ := by
        rw [show -(1 - a) = a - 1 by ring, Real.rpow_sub hp0,
          Real.rpow_one, div_eq_mul_inv]
      _ ≤ B * (p : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right hpB (inv_nonneg.mpr hp0.le)
  calc
    (∏ p ∈ Nat.primesBelow y, (1 + (p : ℝ) ^ (-(1 - a)))) ≤
        Real.exp (∑ p ∈ Nat.primesBelow y, (p : ℝ) ^ (-(1 - a))) :=
      Real.prod_one_add_le_exp_sum _ (fun p ↦ Real.rpow_nonneg (Nat.cast_nonneg p) _)
    _ ≤ Real.exp (B * (1 + Real.log y)) := by
      apply Real.exp_le_exp.mpr
      calc
        (∑ p ∈ Nat.primesBelow y, (p : ℝ) ^ (-(1 - a))) ≤
            ∑ p ∈ Nat.primesBelow y, B * (p : ℝ)⁻¹ := Finset.sum_le_sum hpoint
        _ = B * ∑ p ∈ Nat.primesBelow y, (p : ℝ)⁻¹ := by rw [Finset.mul_sum]
        _ ≤ B * (1 + Real.log y) :=
          mul_le_mul_of_nonneg_left (prime_reciprocal_sum_le y) hB

/-- Explicit unconditional bound: for `x ≥ exp 10000`, take `K = 5` and `c = 1/20`. -/
theorem carmichaelCounting_le_subexp (x : ℝ) (hx : Real.exp 10000 ≤ x) :
    Erdos1057.carmichaelCounting x ≤
      5 * x * Real.exp (-(1 / 20 : ℝ) * Real.sqrt (Real.log x)) := by
  let t : ℝ := Real.sqrt (Real.log x)
  have hx1 : 1 ≤ x := by
    have he : (1 : ℝ) ≤ Real.exp 10000 := by
      exact Real.one_le_exp (by norm_num)
    exact he.trans hx
  have hxpos : 0 < x := by linarith
  have hlog : 10000 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 10000) hx
    simpa only [Real.log_exp] using h
  have hlog0 : 0 ≤ Real.log x := by linarith
  have ht100 : 100 ≤ t := by
    dsimp [t]
    apply (Real.le_sqrt (by norm_num) hlog0).mpr
    norm_num
    exact hlog
  have htpos : 0 < t := by linarith
  have ht2 : t ^ 2 = Real.log x := by
    dsimp [t]
    exact Real.sq_sqrt hlog0
  let E : ℝ := Real.exp (t / 20)
  let y : ℕ := ⌊E⌋₊
  have hEpos : 0 < E := by dsimp [E]; positivity
  have hE4 : 4 ≤ E := by
    have h := Real.add_one_le_exp (t / 20)
    dsimp [E]
    linarith
  have hy : 2 ≤ y := by
    dsimp [y]
    apply Nat.le_floor
    norm_num only [Nat.cast_ofNat]
    linarith
  have hyupper : (y : ℝ) ≤ E := by
    dsimp [y]
    exact Nat.floor_le hEpos.le
  have hden : E / 2 ≤ (y : ℝ) - 1 := by
    have hf : E < (y : ℝ) + 1 := by
      dsimp [y]
      exact Nat.lt_floor_add_one E
    linarith
  have ha : 0 ≤ 2 / t := by positivity
  have hs : 0 ≤ 1 - 2 / t := by
    have hdiv : 2 / t ≤ 1 := (div_le_one₀ htpos).mpr (by linarith)
    linarith
  have hEpow : E ^ (2 / t) = Real.exp (1 / 10) := by
    dsimp [E]
    rw [Real.rpow_def_of_pos (Real.exp_pos _) _, Real.log_exp]
    congr 1
    field_simp [ne_of_gt htpos]
    ring
  have hEpow3 : E ^ (2 / t) ≤ 3 := by
    rw [hEpow]
    exact (Real.exp_le_exp.mpr (by norm_num : (1 / 10 : ℝ) ≤ 1)).trans
      Real.exp_one_lt_three.le
  have hyB : (y : ℝ) ^ (2 / t) ≤ 3 :=
    (Real.rpow_le_rpow (Nat.cast_nonneg y) hyupper ha).trans hEpow3
  have hypos : 0 < (y : ℝ) := by
    have hyR : (2 : ℝ) ≤ y := by exact_mod_cast hy
    linarith
  have hlogy : Real.log y ≤ t / 20 := by
    have h := Real.log_le_log hypos hyupper
    dsimp [E] at h
    simpa only [Real.log_exp] using h
  have hprod : (∏ p ∈ Nat.primesBelow y,
      (1 + (p : ℝ) ^ (-(1 - 2 / t)))) ≤ Real.exp t := by
    calc
      _ ≤ Real.exp (3 * (1 + Real.log y)) :=
        weighted_product_le y (2 / t) 3 ha (by norm_num) hyB
      _ ≤ Real.exp t := by
        apply Real.exp_le_exp.mpr
        linarith
  have hxpow : x ^ (1 - 2 / t) = x * Real.exp (-2 * t) := by
    rw [Real.rpow_def_of_pos hxpos]
    have harg : Real.log x * (1 - 2 / t) = Real.log x + (-2 * t) := by
      rw [← ht2]
      field_simp [ne_of_gt htpos]
      ring
    rw [harg, Real.exp_add, Real.exp_log hxpos]
  have hsmall : x ^ (1 - 2 / t) *
      (∏ p ∈ Nat.primesBelow y, (1 + (p : ℝ) ^ (-(1 - 2 / t)))) ≤
      x * Real.exp (-(1 / 20 : ℝ) * t) := by
    calc
      _ ≤ x ^ (1 - 2 / t) * Real.exp t :=
        mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hxpos.le _)
      _ = x * Real.exp (-t) := by
        rw [hxpow, mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ x * Real.exp (-(1 / 20 : ℝ) * t) := by
        apply mul_le_mul_of_nonneg_left _ hxpos.le
        apply Real.exp_le_exp.mpr
        linarith
  have hlarge : (x + 1) / ((y : ℝ) - 1) ≤
      4 * x * Real.exp (-(1 / 20 : ℝ) * t) := by
    calc
      _ ≤ (2 * x) / (E / 2) :=
        div_le_div₀ (by positivity) (by linarith) (by positivity) hden
      _ = 4 * x * Real.exp (-(1 / 20 : ℝ) * t) := by
        dsimp [E]
        rw [show -(1 / 20 : ℝ) * t = -(t / 20) by ring, Real.exp_neg]
        field_simp
        ring
  have hbound := Erdos1057StrongUpper.counting_le_weighted x y (1 - 2 / t)
    hxpos.le hy hs
  have hfinal := hbound.trans (add_le_add hsmall hlarge)
  dsimp [t] at hfinal
  nlinarith

/-- The same explicit constants give the requested eventual inequality. -/
theorem eventually_carmichaelCounting_le_subexp :
    ∀ᶠ x : ℝ in atTop,
      Erdos1057.carmichaelCounting x ≤
        5 * x * Real.exp (-(1 / 20 : ℝ) * Real.sqrt (Real.log x)) := by
  filter_upwards [eventually_ge_atTop (Real.exp 10000)] with x hx
  exact carmichaelCounting_le_subexp x hx

#print axioms carmichaelCounting_le_subexp
#print axioms eventually_carmichaelCounting_le_subexp

end Erdos1057SubexpUpper
