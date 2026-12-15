import Submission.StrongUpper1057
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A sharper unconditional upper bound for Carmichael numbers

We combine Chebyshev's prime-counting estimate, Abel summation, and the
weighted Carmichael split. This is partial progress on Erdős Problem 1057,
not a resolution of it.
-/

open Nat Real Filter Set Finset MeasureTheory
open scoped Topology BigOperators Nat.Prime

namespace Erdos1057SharperSubexp

/-- A convenient uniform version of Chebyshev's explicit upper bound. -/
theorem primeCounting_le_six (t : ℝ) (ht : 2 ≤ t) :
    (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ 6 * t / Real.log t := by
  have ht0 : 0 < t := by linarith
  have hl : 0 < Real.log t := Real.log_pos (by linarith)
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [Real.log_four_eq]
    linarith [Real.log_two_lt_d9]
  have hlog : Real.log t ≤ 2 * Real.sqrt t := by
    have h := Real.log_le_sub_one_of_pos hsqrt
    rw [Real.log_sqrt ht0.le] at h
    linarith
  have hsqrtlog : Real.sqrt t * Real.log t ≤ 2 * t := by
    have h := mul_le_mul_of_nonneg_left hlog hsqrt.le
    nlinarith [Real.sq_sqrt ht0.le]
  have hcheb := Chebyshev.pi_le_log4_mul_div (x := t) (by linarith)
  rw [Real.log_sqrt ht0.le] at hcheb
  apply (le_div_iff₀ hl).2
  have h := mul_le_mul_of_nonneg_right hcheb hl.le
  have hid : Real.log 4 * t / (Real.log t / 2) * Real.log t =
      2 * Real.log 4 * t := by
    field_simp [ne_of_gt hl]
  rw [add_mul, hid] at h
  nlinarith [mul_nonneg (show 0 ≤ 2 - Real.log 4 by linarith) ht0.le]

/-- The prime indicator, regarded as a real-valued arithmetic function. -/
noncomputable def primeIndicator (n : ℕ) : ℝ := if n.Prime then 1 else 0

theorem sum_primeIndicator (n : ℕ) :
    (∑ k ∈ Finset.Icc 0 n, primeIndicator k) = Nat.primeCounting n := by
  classical
  rw [← Nat.primesLE_card_eq_primeCounting]
  simp [primeIndicator, Nat.primesLE_eq_filter_Icc_zero]

theorem sum_inv_mul_primeIndicator (n : ℕ) :
    (∑ k ∈ Finset.Icc 0 n, (k : ℝ)⁻¹ * primeIndicator k) =
      ∑ p ∈ Nat.primesLE n, (p : ℝ)⁻¹ := by
  classical
  simp [primeIndicator, Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]

/-- Partial summation for the reciprocal primes, including the endpoint 2. -/
theorem reciprocal_primes_eq (z : ℝ) (hz : 2 ≤ z) :
    (∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ)⁻¹) =
      (Nat.primeCounting ⌊z⌋₊ : ℝ) / z +
        ∫ t in (2 : ℝ)..z, (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2 := by
  have hd : ∀ t ∈ Set.Icc (2 : ℝ) z,
      DifferentiableAt ℝ (fun t : ℝ ↦ t⁻¹) t := by
    intro t ht
    exact (hasDerivAt_inv (by linarith [ht.1] : t ≠ 0)).differentiableAt
  have hi : IntegrableOn (deriv (fun t : ℝ ↦ t⁻¹)) (Set.Icc 2 z) volume := by
    rw [deriv_inv']
    apply ContinuousOn.integrableOn_Icc
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero _ ht0
    fun_prop
  have hab := sum_mul_eq_sub_integral_mul₁ primeIndicator (f := fun t : ℝ ↦ t⁻¹)
    (by simp [primeIndicator, Nat.not_prime_zero])
    (by simp [primeIndicator, Nat.not_prime_one]) z hd hi
  rw [sum_inv_mul_primeIndicator, sum_primeIndicator,
    ← intervalIntegral.integral_of_le hz] at hab
  have hderive : ∀ t : ℝ, deriv (fun v : ℝ ↦ v⁻¹) t *
      (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeIndicator k) =
      -((Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2) := by
    intro t
    rw [deriv_inv, sum_primeIndicator]
    ring
  simp_rw [hderive, intervalIntegral.integral_neg] at hab
  simpa [div_eq_mul_inv, mul_comm] using hab

/-- The reciprocal-prime sum has logarithmic order in `log z`. -/
theorem reciprocal_primes_le (z : ℝ) (hz : 2 ≤ z) :
    (∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ)⁻¹) ≤ 18 + 6 * Real.log (Real.log z) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2upper : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hloglog2 : -1 ≤ Real.log (Real.log 2) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hlog2
    have heq : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    rw [heq] at h
    linarith
  have hzpos : 0 < z := by linarith
  have hlogz : (1 / 2 : ℝ) ≤ Real.log z :=
    hlog2.trans (Real.log_le_log (by norm_num) hz)
  have hmain : (Nat.primeCounting ⌊z⌋₊ : ℝ) / z ≤ 12 := by
    calc
      _ ≤ (6 * z / Real.log z) / z :=
        div_le_div_of_nonneg_right (primeCounting_le_six z hz) hzpos.le
      _ = 6 / Real.log z := by field_simp
      _ ≤ 12 := by
        apply (div_le_iff₀ (by linarith : 0 < Real.log z)).2
        linarith
  have hg : IntegrableOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Set.Icc 2 z) volume := by
    apply ContinuousOn.integrableOn_Icc
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero _ ht0
    fun_prop
  have hsint : IntervalIntegrable
      (fun t : ℝ ↦ (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2) volume 2 z := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hz).2
    have heq : (fun t : ℝ ↦ (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2) =
        (fun t : ℝ ↦ (t ^ 2)⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeIndicator k) := by
      funext t
      rw [sum_primeIndicator]
      ring
    rw [heq]
    exact integrableOn_mul_sum_Icc primeIndicator (m := 0) (a := (2 : ℝ))
      (b := z) (by norm_num) hg
  have hint : IntervalIntegrable (fun t : ℝ ↦ 6 * (t⁻¹ / Real.log t)) volume 2 z := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hz).2
    apply ContinuousOn.integrableOn_Icc
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlt : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (by linarith [ht.1]))
    fun_prop
  have hintegral : (∫ t in (2 : ℝ)..z,
      (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2) ≤
      6 * (Real.log (Real.log z) - Real.log (Real.log 2)) := by
    have h := intervalIntegral.integral_mono_on hz hsint hint (fun t ht ↦ by
      have ht0 : 0 < t := by linarith [ht.1]
      calc
        _ ≤ (6 * t / Real.log t) / t ^ 2 :=
          div_le_div_of_nonneg_right (primeCounting_le_six t ht.1) (sq_nonneg t)
        _ = 6 * (t⁻¹ / Real.log t) := by field_simp [ne_of_gt ht0])
    rw [intervalIntegral.integral_const_mul,
      integral_inv_div_log (by norm_num) (by linarith)] at h
    exact h
  rw [reciprocal_primes_eq z hz]
  linarith

/-- A fully explicit Chebyshev--Mertens bound sufficient for the Euler product. -/
theorem prime_reciprocal_sum_le (y : ℕ) (hy : 2 ≤ y) :
    (∑ p ∈ Nat.primesBelow y, (p : ℝ)⁻¹) ≤
      18 + 6 * Real.log (Real.log y) := by
  have hyR : (2 : ℝ) ≤ y := by exact_mod_cast hy
  calc
    _ ≤ ∑ p ∈ Nat.primesLE y, (p : ℝ)⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact Nat.mem_primesLE.mpr ⟨(Nat.lt_of_mem_primesBelow hp).le,
          Nat.prime_of_mem_primesBelow hp⟩
      · intro p hp hnot
        positivity
    _ ≤ 18 + 6 * Real.log (Real.log y) := by
      simpa using reciprocal_primes_le (y : ℝ) hyR

/-- Euler-product estimate using the sharper reciprocal-prime bound. -/
theorem weighted_product_le (y : ℕ) (a B : ℝ) (hy : 2 ≤ y) (ha : 0 ≤ a)
    (hB : 0 ≤ B) (hyB : (y : ℝ) ^ a ≤ B) :
    (∏ p ∈ Nat.primesBelow y, (1 + (p : ℝ) ^ (-(1 - a)))) ≤
      Real.exp (B * (18 + 6 * Real.log (Real.log y))) := by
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
    _ ≤ Real.exp (B * (18 + 6 * Real.log (Real.log y))) := by
      apply Real.exp_le_exp.mpr
      calc
        (∑ p ∈ Nat.primesBelow y, (p : ℝ) ^ (-(1 - a))) ≤
            ∑ p ∈ Nat.primesBelow y, B * (p : ℝ)⁻¹ := Finset.sum_le_sum hpoint
        _ = B * ∑ p ∈ Nat.primesBelow y, (p : ℝ)⁻¹ := by rw [Finset.mul_sum]
        _ ≤ B * (18 + 6 * Real.log (Real.log y)) :=
          mul_le_mul_of_nonneg_left (prime_reciprocal_sum_le y hy) hB

/-- A quadratic lower bound obtained from the elementary exponential inequality. -/
theorem sq_le_exp_two_mul (v : ℝ) (hv : 0 ≤ v) :
    v ^ 2 ≤ Real.exp (2 * v) := by
  have hvexp : v ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
  calc
    v ^ 2 ≤ Real.exp v ^ 2 := pow_le_pow_left₀ hv hvexp 2
    _ = Real.exp (2 * v) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring

/-- Explicit unconditional stronger bound, valid once `x ≥ exp (exp 1000)`. -/
theorem carmichaelCounting_le_sharper (x : ℝ) (hx : Real.exp (Real.exp 1000) ≤ x) :
    Erdos1057.carmichaelCounting x ≤
      5 * x * Real.exp (-(1 / 20 : ℝ) *
        Real.sqrt (Real.log x * Real.log (Real.log x))) := by
  let L : ℝ := Real.log x
  let u : ℝ := Real.log L
  let t : ℝ := Real.sqrt (L * u)
  have hxpos : 0 < x := (Real.exp_pos _).trans_le hx
  have hx1 : 1 ≤ x := by
    exact (Real.one_le_exp (Real.exp_pos 1000).le).trans hx
  have hlog : Real.exp 1000 ≤ L := by
    have h := Real.log_le_log (Real.exp_pos (Real.exp 1000)) hx
    simpa [L] using h
  have hLpos : 0 < L := (Real.exp_pos 1000).trans_le hlog
  have hu : 1000 ≤ u := by
    have h := Real.log_le_log (Real.exp_pos 1000) hlog
    simpa [u] using h
  have hup : 0 ≤ u := by linarith
  have hLbound : (u / 2) ^ 2 ≤ L := by
    have h := sq_le_exp_two_mul (u / 2) (by positivity)
    have heq : 2 * (u / 2) = u := by ring
    rw [heq] at h
    have hexp : Real.exp u = L := Real.exp_log hLpos
    rw [hexp] at h
    exact h
  have hL4u : 4 * u ≤ L := by
    have h := mul_nonneg hup (show 0 ≤ u - 16 by linarith)
    nlinarith
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht2 : t ^ 2 = L * u := by
    dsimp [t]
    exact Real.sq_sqrt (mul_nonneg hLpos.le hup)
  have htu : u ≤ t := by
    dsimp [t]
    apply (Real.le_sqrt hup (mul_nonneg hLpos.le hup)).2
    have hLu : u ≤ L := by linarith
    nlinarith [mul_nonneg hup (sub_nonneg.mpr hLu)]
  have ht1000 : 1000 ≤ t := hu.trans htu
  have htpos : 0 < t := by linarith
  have htL : 2 * t ≤ L := by
    apply (sq_le_sq₀ (by positivity) hLpos.le).1
    have h := mul_le_mul_of_nonneg_left hL4u hLpos.le
    nlinarith [ht2]
  have huquarter : 18 + 6 * u ≤ Real.exp (u / 4) := by
    have h := sq_le_exp_two_mul (u / 8) (by positivity)
    have heq : 2 * (u / 8) = u / 4 := by ring
    rw [heq] at h
    have hmul := mul_nonneg hup (show 0 ≤ u - 1000 by linarith)
    nlinarith
  have hhalf : Real.exp (u / 2) ≤ t := by
    have hexp : (Real.exp (u / 2)) ^ 2 = L := by
      rw [pow_two, ← Real.exp_add, show u / 2 + u / 2 = u by ring]
      exact Real.exp_log hLpos
    dsimp [t]
    apply (Real.le_sqrt (Real.exp_nonneg _) (mul_nonneg hLpos.le hup)).2
    rw [hexp]
    nlinarith [mul_nonneg hLpos.le (show 0 ≤ u - 1 by linarith)]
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
  have hyR : (2 : ℝ) ≤ y := by exact_mod_cast hy
  have hyupper : (y : ℝ) ≤ E := by
    dsimp [y]
    exact Nat.floor_le hEpos.le
  have hden : E / 2 ≤ (y : ℝ) - 1 := by
    have hf : E < (y : ℝ) + 1 := by
      dsimp [y]
      exact Nat.lt_floor_add_one E
    linarith
  have ha : 0 ≤ 2 * t / L := by positivity
  have hs : 0 ≤ 1 - 2 * t / L := by
    have hdiv : 2 * t / L ≤ 1 := (div_le_one₀ hLpos).2 htL
    linarith
  have hEpow : E ^ (2 * t / L) = Real.exp (u / 10) := by
    dsimp [E]
    rw [Real.rpow_def_of_pos (Real.exp_pos _) _, Real.log_exp]
    congr 1
    field_simp [ne_of_gt hLpos]
    nlinarith [ht2]
  have hyB : (y : ℝ) ^ (2 * t / L) ≤ Real.exp (u / 10) := by
    exact (Real.rpow_le_rpow (Nat.cast_nonneg y) hyupper ha).trans_eq hEpow
  have hypos : 0 < (y : ℝ) := by linarith
  have hlogy : Real.log y ≤ t / 20 := by
    have h := Real.log_le_log hypos hyupper
    dsimp [E] at h
    simpa only [Real.log_exp] using h
  have hlogypos : 0 < Real.log y := Real.log_pos (by linarith)
  have hloglogy : Real.log (Real.log y) ≤ u := by
    have hlogyL : Real.log y ≤ L := by linarith
    exact Real.log_le_log hlogypos hlogyL
  have hcost : Real.exp (u / 10) * (18 + 6 * Real.log (Real.log y)) ≤ t := by
    calc
      _ ≤ Real.exp (u / 10) * Real.exp (u / 4) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        linarith
      _ = Real.exp (u / 10 + u / 4) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (u / 2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ t := hhalf
  have hprod : (∏ p ∈ Nat.primesBelow y,
      (1 + (p : ℝ) ^ (-(1 - 2 * t / L)))) ≤ Real.exp t := by
    calc
      _ ≤ Real.exp (Real.exp (u / 10) * (18 + 6 * Real.log (Real.log y))) :=
        weighted_product_le y (2 * t / L) (Real.exp (u / 10)) hy ha
          (Real.exp_nonneg _) hyB
      _ ≤ Real.exp t := Real.exp_le_exp.mpr hcost
  have hxpow : x ^ (1 - 2 * t / L) = x * Real.exp (-2 * t) := by
    rw [Real.rpow_def_of_pos hxpos]
    have harg : Real.log x * (1 - 2 * t / L) = Real.log x + (-2 * t) := by
      change L * (1 - 2 * t / L) = L + (-2 * t)
      field_simp [ne_of_gt hLpos]
      ring
    rw [harg, Real.exp_add, Real.exp_log hxpos]
  have hsmall : x ^ (1 - 2 * t / L) *
      (∏ p ∈ Nat.primesBelow y, (1 + (p : ℝ) ^ (-(1 - 2 * t / L)))) ≤
      x * Real.exp (-(1 / 20 : ℝ) * t) := by
    calc
      _ ≤ x ^ (1 - 2 * t / L) * Real.exp t :=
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
  have hbound := Erdos1057StrongUpper.counting_le_weighted x y (1 - 2 * t / L)
    hxpos.le hy hs
  have hfinal := hbound.trans (add_le_add hsmall hlarge)
  dsimp [t, u, L] at hfinal
  nlinarith

/-- The sharper unconditional upper bound in eventual form. -/
theorem eventually_carmichaelCounting_le_sharper :
    ∀ᶠ x : ℝ in atTop,
      Erdos1057.carmichaelCounting x ≤
        5 * x * Real.exp (-(1 / 20 : ℝ) *
          Real.sqrt (Real.log x * Real.log (Real.log x))) := by
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1000))] with x hx
  exact carmichaelCounting_le_sharper x hx

#print axioms primeCounting_le_six
#print axioms reciprocal_primes_eq
#print axioms prime_reciprocal_sum_le
#print axioms weighted_product_le
#print axioms carmichaelCounting_le_sharper
#print axioms eventually_carmichaelCounting_le_sharper

end Erdos1057SharperSubexp
