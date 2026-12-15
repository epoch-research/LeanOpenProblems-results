/-
The floor/log comparison lemma below is adapted from
LeanPool/Erdos1196/Preliminaries.lean, Copyright (c) 2026 Math Inc.,
released under Apache 2.0.
-/
import Submission.PrimePowerMertens970

/-!
# A uniform reciprocal-prime interval estimate

Starting from the ported bounded-error estimate for `∑ Λ(n)/n`, Abel
summation with weight `1/log t` gives a *uniform* estimate for differences of
prime-reciprocal sums.  The correction from proper prime powers is bounded by
the elementary summability of `Λ(n)/n` on non-primes, whose geometric-series
proof is isolated in `Submission.PrimePowerMertens970` without importing
Dirichlet L-functions or the prime number theorem.

All endpoints in this file are natural numbers; the error depends only on the
lower endpoint and tends to zero uniformly in the upper endpoint.
-/

open Finset Filter MeasureTheory
open scoped ArithmeticFunction BigOperators

namespace Erdos970Mertens

/-- The natural-index coefficient in the first Mertens estimate. -/
noncomputable def mangoldtCoeff (n : ℕ) : ℝ := Λ n / (n : ℝ)

/-- The continuous kernel produced by Abel summation with `1 / log t`. -/
noncomputable def logKernel (t : ℝ) : ℝ := t⁻¹ / (Real.log t) ^ 2

lemma mertensPartialSum_eq_sum_Icc_zero (n : ℕ) :
    mertensPartialSum n = (Finset.Icc 0 n).sum mangoldtCoeff := by
  rw [mertensPartialSum, ← Finset.add_sum_Ioc_eq_sum_Icc
    (f := mangoldtCoeff) (Nat.zero_le n)]
  simp [mangoldtCoeff, show Finset.Ioc 0 n = Finset.Icc 1 n from rfl]

/-- The change from `log ⌊t⌋` to `log t` has bounded error for `t ≥ 2`. -/
lemma abs_log_floor_sub_log_le_log_two {t : ℝ} (ht : 2 ≤ t) :
    |Real.log ((⌊t⌋₊ : ℕ) : ℝ) - Real.log t| ≤ Real.log 2 := by
  have hfloor_pos : 0 < ((⌊t⌋₊ : ℕ) : ℝ) := by
    have hfloor_one : (1 : ℝ) < ((⌊t⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le one_lt_two (Nat.le_floor ht)
    linarith
  have ht_pos : 0 < t := by linarith
  have hfloor_le : ((⌊t⌋₊ : ℕ) : ℝ) ≤ t := Nat.floor_le ht_pos.le
  have htwo : t ≤ ((⌊t⌋₊ : ℕ) : ℝ) * 2 := by
    have hlt : t < ((⌊t⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one t
    grind only
  have hsub_nonneg : 0 ≤ Real.log t - Real.log ((⌊t⌋₊ : ℕ) : ℝ) :=
    sub_nonneg.mpr (Real.log_le_log hfloor_pos hfloor_le)
  have habs : Real.log ((⌊t⌋₊ : ℕ) : ℝ) - Real.log t ≤ 0 := by linarith
  rw [abs_of_nonpos habs, neg_sub, ← Real.log_div
    (show t ≠ 0 by linarith) (show (((⌊t⌋₊ : ℕ) : ℝ) ≠ 0) by positivity)]
  have hratio_pos : 0 < t / (((⌊t⌋₊ : ℕ) : ℝ)) := by positivity
  refine Real.log_le_log hratio_pos ?_
  exact (div_le_iff₀' hfloor_pos).mpr htwo

/-- The Mertens error remains bounded when the cutoff is a real number. -/
lemma abs_mertens_floor_error {C : ℝ}
    (hC : ∀ ⦃n : ℕ⦄, 2 ≤ n → |mertensPartialSum n - Real.log (n : ℝ)| ≤ C)
    {t : ℝ} (ht : 2 ≤ t) :
    |mertensPartialSum ⌊t⌋₊ - Real.log t| ≤ C + Real.log 2 := by
  have hfloor : 2 ≤ ⌊t⌋₊ := Nat.le_floor ht
  calc
    |mertensPartialSum ⌊t⌋₊ - Real.log t| ≤
        |mertensPartialSum ⌊t⌋₊ - Real.log ((⌊t⌋₊ : ℕ) : ℝ)| +
          |Real.log ((⌊t⌋₊ : ℕ) : ℝ) - Real.log t| := abs_sub_le _ _ _
    _ ≤ C + Real.log 2 := add_le_add (hC hfloor) (abs_log_floor_sub_log_le_log_two ht)

/-- Exact Abel identity for `Λ(n)/(n log n)` on a natural interval. -/
lemma mangoldt_reciprocal_abel (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) :
    (∑ n ∈ Ioc a b, (Real.log (n : ℝ))⁻¹ * mangoldtCoeff n) =
      (Real.log (b : ℝ))⁻¹ * mertensPartialSum b -
        (Real.log (a : ℝ))⁻¹ * mertensPartialSum a +
          ∫ t in (a : ℝ)..b, logKernel t * mertensPartialSum ⌊t⌋₊ := by
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have haR : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have hdiff : ∀ t ∈ Set.Icc (a : ℝ) b,
      DifferentiableAt ℝ (fun x : ℝ ↦ (Real.log x)⁻¹) t := by
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le haR ht.1
    exact Real.differentiableAt_inv_log (by linarith) (by linarith) (by linarith)
  have hcont : ContinuousOn logKernel (Set.Icc (a : ℝ) b) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have ht1 : 1 < t := by linarith [ht.1]
    have htlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    change ContinuousWithinAt (fun x : ℝ ↦ x⁻¹ / (Real.log x) ^ 2) _ t
    exact ((continuousAt_id.inv₀ ht0).div ((Real.continuousAt_log ht0).pow 2)
      (pow_ne_zero 2 htlog)).continuousWithinAt
  have hint : IntegrableOn (deriv (fun x : ℝ ↦ (Real.log x)⁻¹))
      (Set.Icc (a : ℝ) b) := by
    rw [Real.deriv_inv_log]
    have hEq : (fun x : ℝ ↦ -x⁻¹ / Real.log x ^ 2) = fun x ↦ -logKernel x := by
      ext x; simp [logKernel, neg_div]
    rw [hEq]
    exact hcont.neg.integrableOn_Icc
  have h := sum_mul_eq_sub_sub_integral_mul' mangoldtCoeff hab hdiff hint
  simp only [← mertensPartialSum_eq_sum_Icc_zero, Real.deriv_inv_log] at h
  rw [← intervalIntegral.integral_of_le habR] at h
  have hInt : (∫ t in (a : ℝ)..b, (-t⁻¹ / Real.log t ^ 2) * mertensPartialSum ⌊t⌋₊) =
      -(∫ t in (a : ℝ)..b, logKernel t * mertensPartialSum ⌊t⌋₊) := by
    rw [← intervalIntegral.integral_neg]
    congr 1
    funext t
    simp [logKernel, neg_div]
  rw [hInt] at h
  linarith

/-- Abel summation of the bounded-error first Mertens estimate.  The bound is
uniform in the upper endpoint. -/
theorem mangoldt_reciprocal_interval_estimate (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ ⦃n : ℕ⦄, 2 ≤ n → |mertensPartialSum n - Real.log (n : ℝ)| ≤ C)
    (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) :
    |(∑ n ∈ Ioc a b, (Real.log (n : ℝ))⁻¹ * mangoldtCoeff n) -
        (Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)))| ≤
      (3 * C + Real.log 2) / Real.log (a : ℝ) := by
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have haR : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have hbR : (1 : ℝ) < b := by linarith
  have hloga : 0 < Real.log (a : ℝ) := Real.log_pos haR
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hbR
  have hlogle : Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
    Real.log_le_log (by linarith) habR
  have hinv : (Real.log (b : ℝ))⁻¹ ≤ (Real.log (a : ℝ))⁻¹ :=
    (inv_le_inv₀ hlogb hloga).mpr hlogle
  let D : ℝ := C + Real.log 2
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hcont : ContinuousOn logKernel (Set.Icc (a : ℝ) b) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have ht1 : 1 < t := by linarith [ht.1]
    have htlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    change ContinuousWithinAt (fun x : ℝ ↦ x⁻¹ / (Real.log x) ^ 2) _ t
    exact ((continuousAt_id.inv₀ ht0).div ((Real.continuousAt_log ht0).pow 2)
      (pow_ne_zero 2 htlog)).continuousWithinAt
  have hcontlog : ContinuousOn Real.log (Set.Icc (a : ℝ) b) := by
    intro t ht
    exact (Real.continuousAt_log (by linarith [ht.1])).continuousWithinAt
  have hik : IntervalIntegrable logKernel volume (a : ℝ) b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le habR]
    exact hcont.integrableOn_Icc
  have himodel : IntervalIntegrable (fun t : ℝ ↦ logKernel t * Real.log t)
      volume (a : ℝ) b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le habR]
    exact (hcont.mul hcontlog).integrableOn_Icc
  have hisum : IntervalIntegrable (fun t : ℝ ↦ logKernel t * mertensPartialSum ⌊t⌋₊)
      volume (a : ℝ) b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le habR]
    have h := integrableOn_mul_sum_Icc mangoldtCoeff (m := 0)
      (show (0 : ℝ) ≤ a by positivity) hcont.integrableOn_Icc
    simpa only [← mertensPartialSum_eq_sum_Icc_zero] using h
  have hierr : IntervalIntegrable
      (fun t : ℝ ↦ logKernel t * (mertensPartialSum ⌊t⌋₊ - Real.log t))
      volume (a : ℝ) b := by
    have h := hisum.sub himodel
    convert h using 1; ext t; ring
  have hifloor (t : ℝ) (ht : t ∈ Set.Icc (a : ℝ) b) :
      |mertensPartialSum ⌊t⌋₊ - Real.log t| ≤ D := by
    apply abs_mertens_floor_error hC
    have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
    linarith [ht.1]
  have hknonneg (t : ℝ) (ht : t ∈ Set.Icc (a : ℝ) b) : 0 ≤ logKernel t := by
    have ht0 : 0 ≤ t := by linarith [ht.1]
    dsimp [logKernel]
    positivity
  have hiupper := intervalIntegral.integral_mono_on habR hierr (hik.const_mul D) (by
    intro t ht
    have h := (abs_le.mp (hifloor t ht)).2
    have hm := mul_le_mul_of_nonneg_left h (hknonneg t ht)
    nlinarith)
  have hilower := intervalIntegral.integral_mono_on habR ((hik.const_mul D).neg) hierr (by
    intro t ht
    change -(D * logKernel t) ≤ _
    have h := (abs_le.mp (hifloor t ht)).1
    have hm := mul_le_mul_of_nonneg_left h (hknonneg t ht)
    nlinarith)
  change (∫ t in (a : ℝ)..b, -(D * logKernel t)) ≤ _ at hilower
  have hikval : (∫ t in (a : ℝ)..b, logKernel t) =
      (Real.log (a : ℝ))⁻¹ - (Real.log (b : ℝ))⁻¹ := by
    simpa only [logKernel] using integral_inv_div_log_sq haR hbR
  rw [intervalIntegral.integral_const_mul, hikval] at hiupper
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, hikval] at hilower
  have hDinv : 0 ≤ D * (Real.log (b : ℝ))⁻¹ := mul_nonneg hD0 (inv_nonneg.mpr hlogb.le)
  have hiabs : |∫ t in (a : ℝ)..b,
        logKernel t * (mertensPartialSum ⌊t⌋₊ - Real.log t)| ≤
      D * (Real.log (a : ℝ))⁻¹ := by
    apply abs_le.mpr
    constructor <;> nlinarith
  have himodelval : (∫ t in (a : ℝ)..b, logKernel t * Real.log t) =
      Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)) := by
    calc
      _ = ∫ t in (a : ℝ)..b, t⁻¹ / Real.log t := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht1 : 1 < t := by
          have := (Set.uIcc_of_le habR ▸ ht).1
          linarith
        have htlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
        dsimp [logKernel]
        field_simp
      _ = _ := integral_inv_div_log haR hbR
  have hierrval : (∫ t in (a : ℝ)..b,
        logKernel t * (mertensPartialSum ⌊t⌋₊ - Real.log t)) =
      (∫ t in (a : ℝ)..b, logKernel t * mertensPartialSum ⌊t⌋₊) -
        (Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ))) := by
    calc
      _ = ∫ t in (a : ℝ)..b,
          (logKernel t * mertensPartialSum ⌊t⌋₊ - logKernel t * Real.log t) := by
        congr 1; funext t; ring
      _ = _ := by rw [intervalIntegral.integral_sub hisum himodel, himodelval]
  have hprod_a : (Real.log (a : ℝ))⁻¹ * Real.log (a : ℝ) = 1 :=
    inv_mul_cancel₀ hloga.ne'
  have hprod_b : (Real.log (b : ℝ))⁻¹ * Real.log (b : ℝ) = 1 :=
    inv_mul_cancel₀ hlogb.ne'
  have habel := mangoldt_reciprocal_abel a b ha hab
  have heq : (∑ n ∈ Ioc a b, (Real.log (n : ℝ))⁻¹ * mangoldtCoeff n) -
        (Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ))) =
      ((Real.log (b : ℝ))⁻¹ * (mertensPartialSum b - Real.log (b : ℝ))) -
        ((Real.log (a : ℝ))⁻¹ * (mertensPartialSum a - Real.log (a : ℝ))) +
          (∫ t in (a : ℝ)..b,
            logKernel t * (mertensPartialSum ⌊t⌋₊ - Real.log t)) := by
    rw [hierrval]
    nlinarith [habel, hprod_a, hprod_b]
  have haabs : |(Real.log (a : ℝ))⁻¹ *
        (mertensPartialSum a - Real.log (a : ℝ))| ≤
      C * (Real.log (a : ℝ))⁻¹ := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hloga.le)]
    have h := mul_le_mul_of_nonneg_left (hC ha) (inv_nonneg.mpr hloga.le)
    nlinarith
  have hbabs : |(Real.log (b : ℝ))⁻¹ *
        (mertensPartialSum b - Real.log (b : ℝ))| ≤
      C * (Real.log (a : ℝ))⁻¹ := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hlogb.le)]
    have h := mul_le_mul_of_nonneg_left (hC (ha.trans hab)) (inv_nonneg.mpr hlogb.le)
    have hh := mul_le_mul_of_nonneg_left hinv hC0
    nlinarith
  rw [heq]
  calc
    _ ≤ |(Real.log (b : ℝ))⁻¹ * (mertensPartialSum b - Real.log (b : ℝ)) -
          (Real.log (a : ℝ))⁻¹ * (mertensPartialSum a - Real.log (a : ℝ))| +
        |∫ t in (a : ℝ)..b, logKernel t * (mertensPartialSum ⌊t⌋₊ - Real.log t)| :=
      abs_add_le _ _
    _ ≤ (|(Real.log (b : ℝ))⁻¹ * (mertensPartialSum b - Real.log (b : ℝ))| +
          |(Real.log (a : ℝ))⁻¹ * (mertensPartialSum a - Real.log (a : ℝ))|) +
        |∫ t in (a : ℝ)..b, logKernel t * (mertensPartialSum ⌊t⌋₊ - Real.log t)| :=
      by gcongr; exact abs_sub _ _
    _ ≤ (C * (Real.log (a : ℝ))⁻¹ + C * (Real.log (a : ℝ))⁻¹) +
        D * (Real.log (a : ℝ))⁻¹ := add_le_add (add_le_add hbabs haabs) hiabs
    _ = (3 * C + Real.log 2) / Real.log (a : ℝ) := by dsimp [D]; ring

/-- `Λ(n)/n` with the prime terms removed. -/
noncomputable def nonprimeCoeff (n : ℕ) : ℝ :=
  (if n.Prime then 0 else Λ n) / (n : ℝ)

lemma nonprimeCoeff_nonneg (n : ℕ) : 0 ≤ nonprimeCoeff n := by
  unfold nonprimeCoeff
  split_ifs <;> positivity

/-- The prime-power correction is summable by an elementary geometric-series
argument. -/
lemma nonprimeCoeff_summable : Summable nonprimeCoeff :=
  Erdos970PrimePower.summable_nonprime_vonMangoldt_div

/-- A finite constant majorizing the total proper-prime-power correction. -/
noncomputable def primePowerMass : ℝ := ∑' n : ℕ, nonprimeCoeff n

lemma primePowerMass_nonneg : 0 ≤ primePowerMass :=
  tsum_nonneg nonprimeCoeff_nonneg

/-- Discarding the non-prime terms changes an interval sum by at most
`primePowerMass / log a`. -/
lemma nonprime_correction_bound (a b : ℕ) (ha : 2 ≤ a) :
    let W := ∑ n ∈ Ioc a b, (Real.log (n : ℝ))⁻¹ * mangoldtCoeff n
    let P := ∑ p ∈ (Ioc a b).filter Nat.Prime, (p : ℝ)⁻¹
    0 ≤ W - P ∧ W - P ≤ primePowerMass / Real.log (a : ℝ) := by
  classical
  dsimp only
  have haR : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have hloga : 0 < Real.log (a : ℝ) := Real.log_pos haR
  have hpresentation : (∑ p ∈ (Ioc a b).filter Nat.Prime, (p : ℝ)⁻¹) =
      ∑ n ∈ Ioc a b, if n.Prime then (n : ℝ)⁻¹ else 0 := by
    rw [Finset.sum_filter]
  have hsum : (∑ n ∈ Ioc a b, (Real.log (n : ℝ))⁻¹ * mangoldtCoeff n) -
      (∑ p ∈ (Ioc a b).filter Nat.Prime, (p : ℝ)⁻¹) =
      ∑ n ∈ Ioc a b, (Real.log (n : ℝ))⁻¹ * nonprimeCoeff n := by
    rw [hpresentation, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hp : n.Prime
    · have hlog : Real.log (n : ℝ) ≠ 0 := hp.log_pos.ne'
      simp only [hp, ↓reduceIte, nonprimeCoeff, mangoldtCoeff,
        ArithmeticFunction.vonMangoldt_apply_prime hp, zero_div, mul_zero]
      field_simp
      ring
    · simp [hp, nonprimeCoeff, mangoldtCoeff]
  rw [hsum]
  constructor
  · apply Finset.sum_nonneg
    intro n hn
    have hn1 : (1 : ℝ) < n := by
      have han := (Finset.mem_Ioc.mp hn).1
      exact_mod_cast (show 1 < n by omega)
    exact mul_nonneg (inv_nonneg.mpr (Real.log_pos hn1).le) (nonprimeCoeff_nonneg n)
  · have hmass : (∑ n ∈ Ioc a b, nonprimeCoeff n) ≤ primePowerMass :=
      nonprimeCoeff_summable.sum_le_tsum _ (fun n _ ↦ nonprimeCoeff_nonneg n)
    have hpoint (n : ℕ) (hn : n ∈ Ioc a b) :
        (Real.log (n : ℝ))⁻¹ * nonprimeCoeff n ≤
          (Real.log (a : ℝ))⁻¹ * nonprimeCoeff n := by
      have han := (Finset.mem_Ioc.mp hn).1
      have hnR : (a : ℝ) ≤ n := by exact_mod_cast han.le
      have hn1 : (1 : ℝ) < n := by linarith
      have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
      have hlogle := Real.log_le_log (by linarith : (0 : ℝ) < a) hnR
      have hinv := (inv_le_inv₀ hlogn hloga).mpr hlogle
      exact mul_le_mul_of_nonneg_right hinv (nonprimeCoeff_nonneg n)
    calc
      _ ≤ ∑ n ∈ Ioc a b, (Real.log (a : ℝ))⁻¹ * nonprimeCoeff n :=
        Finset.sum_le_sum hpoint
      _ = (Real.log (a : ℝ))⁻¹ * ∑ n ∈ Ioc a b, nonprimeCoeff n := by rw [Finset.mul_sum]
      _ ≤ (Real.log (a : ℝ))⁻¹ * primePowerMass :=
        mul_le_mul_of_nonneg_left hmass (inv_nonneg.mpr hloga.le)
      _ = primePowerMass / Real.log (a : ℝ) := by ring

/-- Uniform interval form of Mertens' second theorem: the difference between
`∑_{a < p ≤ b} 1/p` and `log log b - log log a` is `O(1/log a)`, uniformly
for all upper endpoints `b ≥ a ≥ 2`. -/
theorem prime_reciprocal_mertens :
    ∃ D : ℝ, 0 < D ∧ ∀ a b : ℕ, 2 ≤ a → a ≤ b →
      |(∑ p ∈ (Ioc a b).filter Nat.Prime, (p : ℝ)⁻¹) -
          (Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)))| ≤
        D / Real.log (a : ℝ) := by
  obtain ⟨C, hCpos, hC⟩ := mertensEstimate
  refine ⟨3 * C + Real.log 2 + primePowerMass, by
    have := primePowerMass_nonneg
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity, ?_⟩
  intro a b ha hab
  let W : ℝ := ∑ n ∈ Ioc a b, (Real.log (n : ℝ))⁻¹ * mangoldtCoeff n
  let P : ℝ := ∑ p ∈ (Ioc a b).filter Nat.Prime, (p : ℝ)⁻¹
  let L : ℝ := Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ))
  have hW : |W - L| ≤ (3 * C + Real.log 2) / Real.log (a : ℝ) :=
    mangoldt_reciprocal_interval_estimate C hCpos.le hC a b ha hab
  have hdiff : 0 ≤ W - P ∧ W - P ≤ primePowerMass / Real.log (a : ℝ) :=
    nonprime_correction_bound a b ha
  change |P - L| ≤ _
  have heq : P - L = (W - L) - (W - P) := by ring
  rw [heq]
  calc
    _ ≤ |W - L| + |W - P| := abs_sub _ _
    _ = |W - L| + (W - P) := by rw [abs_of_nonneg hdiff.1]
    _ ≤ (3 * C + Real.log 2) / Real.log (a : ℝ) +
        primePowerMass / Real.log (a : ℝ) := add_le_add hW hdiff.2
    _ = (3 * C + Real.log 2 + primePowerMass) / Real.log (a : ℝ) := by ring

#print axioms mangoldt_reciprocal_interval_estimate
#print axioms nonprimeCoeff_summable
#print axioms prime_reciprocal_mertens

end Erdos970Mertens
