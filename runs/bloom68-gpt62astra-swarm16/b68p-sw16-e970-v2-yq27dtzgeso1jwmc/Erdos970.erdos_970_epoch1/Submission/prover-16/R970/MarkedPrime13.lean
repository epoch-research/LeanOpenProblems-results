import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.IntervalCases

/-!
# Many primes in the small rational graph window

Mathlib's elementary upper bound for `π(x)` has coefficient `log 4`. Its
stock lower bound (coefficient `log 2`) is insufficient at ratio `18/11`.
We improve just the lower bound, using Chebyshev's period-30 weight on the
von Mangoldt sum. No prime number theorem or progression hypothesis is needed.
-/

namespace Erdos970.MarkedSmall

open Finset Filter Real
open scoped ArithmeticFunction Chebyshev

/-- Logarithm of `n!`, written as a sum so that both divisor counting and
integral comparison apply directly. -/
private noncomputable def logFac (n : ℕ) : ℝ := ∑ i ∈ Ioc 0 n, log i

private lemma logFac_eq_sum {n m : ℕ} (h : n ≤ m) :
    logFac n = ∑ d ∈ Ioc 0 m, Λ d * ((n / d : ℕ) : ℝ) := by
  calc
    logFac n = ∑ d ∈ Ioc 0 n, Λ d * ((n / d : ℕ) : ℝ) := by
      simpa only [logFac, ArithmeticFunction.vonMangoldt_mul_zeta, ArithmeticFunction.log_apply]
        using ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum ArithmeticFunction.vonMangoldt n
    _ = _ := by
      apply sum_subset (Ioc_subset_Ioc_right h)
      intro d hd hd'
      have hnd : n < d := by simp only [mem_Ioc] at hd hd'; omega
      simp [Nat.div_eq_of_lt hnd]

/-- The Chebyshev weight is at most one. All divisions here are natural
number divisions; after reduction modulo 30 there are only 30 cases. -/
private lemma weight_le_one (k : ℕ) : k + k / 30 ≤ k / 2 + k / 3 + k / 5 + 1 := by
  have h := Nat.mod_lt k (by decide : 0 < 30)
  have e := Nat.mod_add_div k 30
  generalize hr : k % 30 = r at h e
  interval_cases r <;> omega

private lemma chebyshev_weight_bound (n : ℕ) :
    logFac n + logFac (n / 30) ≤ logFac (n / 2) + logFac (n / 3) + logFac (n / 5) + ψ n := by
  rw [logFac_eq_sum (le_refl n), logFac_eq_sum (Nat.div_le_self n 30),
    logFac_eq_sum (Nat.div_le_self n 2), logFac_eq_sum (Nat.div_le_self n 3),
    logFac_eq_sum (Nat.div_le_self n 5), Chebyshev.psi, Nat.floor_natCast]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  rw [Nat.div_right_comm n 30 d, Nat.div_right_comm n 2 d, Nat.div_right_comm n 3 d,
    Nat.div_right_comm n 5 d]
  let k := n / d
  have hw : (k : ℝ) + ↑(k / 30) ≤ ↑(k / 2) + ↑(k / 3) + ↑(k / 5) + (1 : ℝ) := by
    exact_mod_cast weight_le_one k
  simpa only [mul_add, mul_one, k] using
    mul_le_mul_of_nonneg_left hw (ArithmeticFunction.vonMangoldt_nonneg (n := d))

/-- The two elementary integral bounds for the logarithmic factorial. -/
private lemma logFac_bounds {n : ℕ} (hn : 1 ≤ n) :
    n * log n - n + 1 ≤ logFac n ∧ logFac n ≤ n * log n - n + 1 + log n := by
  have hmono : MonotoneOn log (Set.Icc ((1 : ℕ) : ℝ) (n : ℝ)) :=
    fun _ hx _ _ h => log_le_log (lt_of_lt_of_le (by norm_num) hx.1) h
  have hI : Ioc 0 n = Ico 1 (n + 1) := by ext i; simp; omega
  have hlo := hmono.integral_le_sum_Ico hn
  have hhi := hmono.sum_le_integral_Ico hn
  simp only [Nat.cast_one, integral_log, log_one, mul_zero, sub_zero] at hlo hhi
  rw [sum_Ico_add' (fun i : ℕ => log i) 1 n 1] at hlo
  constructor
  · rw [logFac, hI, sum_eq_sum_Ico_succ_bot (by omega : 1 < n + 1)]
    simpa using hlo
  · rw [logFac, hI, sum_Ico_succ_top hn]
    linarith

/-- Main coefficient at a block of size `30*n`. The inequality has slack:
its left hand side divided by 30 is `0.92`, rather than the sharp `0.92129…`. -/
private lemma block_coefficient : (27.6 : ℝ) ≤
    30 * log 30 - 15 * log 15 - 10 * log 10 - 6 * log 6 := by
  rw [show (30 : ℝ) = 2 * (3 * 5) by norm_num, show (15 : ℝ) = 3 * 5 by norm_num,
    show (10 : ℝ) = 2 * 5 by norm_num, show (6 : ℝ) = 2 * 3 by norm_num]
  simp (disch := norm_num) only [log_mul]
  linarith only [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9]

private lemma psi_block_lower {n : ℕ} (hn : 0 < n) :
    27.6 * n - 1 - 3 * log (30 * (n : ℝ)) ≤ ψ (30 * (n : ℝ)) := by
  have H := chebyshev_weight_bound (30 * n)
  rw [show 30 * n / 30 = n by omega, show 30 * n / 2 = 15 * n by omega,
    show 30 * n / 3 = 10 * n by omega, show 30 * n / 5 = 6 * n by omega,
    Nat.cast_mul, Nat.cast_ofNat] at H
  have hb (k : ℕ) (hk : 0 < k) (hk' : k ≤ 30) :
      let t := (k : ℝ) * n
      let main := t * (log k + log n) - t + 1
      main ≤ logFac (k*n) ∧ logFac (k*n) ≤ main + log (30 * (n : ℝ)) := by
    dsimp only
    have h := logFac_bounds (Nat.mul_pos hk hn)
    rw [Nat.cast_mul] at h
    have hl := log_mul (x := (k : ℝ)) (y := (n : ℝ)) (by positivity) (by positivity)
    rw [← hl]
    refine ⟨h.1, h.2.trans ?_⟩
    gcongr
    exact_mod_cast hk'
  have h₁ := (hb 1 (by decide) (by decide)).1
  simp only [Nat.cast_one, log_one, zero_add, one_mul] at h₁
  have h₃₀ := (hb 30 (by decide) (by decide)).1
  have h₁₅ := (hb 15 (by decide) (by decide)).2
  have h₁₀ := (hb 10 (by decide) (by decide)).2
  have h₆ := (hb 6 (by decide) (by decide)).2
  push_cast at h₃₀ h₁₅ h₁₀ h₆
  linarith only [H, h₁, h₃₀, h₁₅, h₁₀, h₆,
    mul_le_mul_of_nonneg_right block_coefficient (Nat.cast_nonneg (α := ℝ) n)]

/-- An elementary lower bound stronger than Mathlib's `log 2` coefficient.
Take the last complete block of length 30, then absorb its logarithmic error. -/
theorem eventually_psi_lower : ∀ᶠ x : ℝ in atTop, 0.9 * x ≤ ψ x := by
  filter_upwards [eventually_ge_atTop (4000 : ℝ),
    isLittleO_log_id_atTop.bound (by norm_num : 0 < (1 / 300 : ℝ))] with x hx herr
  let n := ⌊x / 30⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr (by linarith)
  have hnx : 30 * (n : ℝ) ≤ x := by linarith [Nat.floor_le (by linarith : 0 ≤ x / 30)]
  have hxn : x / 30 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlog := log_le_log (by positivity : 0 < 30 * (n : ℝ)) hnx
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (log_nonneg (by linarith : 1 ≤ x)),
    abs_of_nonneg (by linarith : 0 ≤ x)] at herr
  exact le_trans (by linarith [psi_block_lower hn]) (Chebyshev.psi_mono hnx)

/-- The primes in the real half-open interval `(X, Y]`. -/
noncomputable def primesIoc (X Y : ℝ) : Finset ℕ := (Ioc ⌊X⌋₊ ⌊Y⌋₊).filter Nat.Prime

@[simp] theorem mem_primesIoc {p : ℕ} {X Y : ℝ} :
    p ∈ primesIoc X Y ↔ p.Prime ∧ X < (p : ℝ) ∧ (p : ℝ) ≤ Y := by
  by_cases hp : p.Prime
  · simp [primesIoc, hp, Nat.floor_lt' hp.ne_zero, Nat.le_floor_iff' hp.ne_zero]
  · simp [primesIoc, hp]

theorem primesIoc_card_eq_primeCounting_sub {X Y : ℝ} (hXY : X ≤ Y) :
    (primesIoc X Y).card = ⌊Y⌋₊.primeCounting - ⌊X⌋₊.primeCounting := by
  have h : primesIoc X Y = ⌊Y⌋₊.primesLE \ ⌊X⌋₊.primesLE := by
    ext p
    simp only [primesIoc, mem_filter, mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE]
    grind
  rw [h, card_sdiff_of_subset (Nat.primesLE_mono (Nat.floor_le_floor hXY))]
  simp only [Nat.primesLE_card_eq_primeCounting]

/-- A quantitative, unconditional form with the explicit witness `C = 1/20`. -/
theorem eventually_primesIoc_lower : ∀ᶠ X : ℝ in atTop,
    (1 / 20 : ℝ) * X / log X ≤ ((primesIoc X ((18 / 11) * X)).card : ℝ) := by
  have h4 : log 4 < 1.4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    linarith [log_two_lt_d9]
  have hπ : ∀ᶠ x : ℝ in atTop, (⌊x⌋₊.primeCounting : ℝ) ≤ 1.4 * x / log x := by
    rw [show (1.4 : ℝ) = log 4 + (1.4 - log 4) by ring]
    exact Chebyshev.eventually_primeCounting_le (sub_pos.mpr h4)
  have hψ := (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 18 / 11)).eventually
    eventually_psi_lower
  filter_upwards [eventually_ge_atTop (2 : ℝ), tendsto_log_atTop.eventually_ge_atTop 100, hπ, hψ]
    with X hX hlogX hπX hψY
  let Y := (18 / 11 : ℝ) * X
  have hXY : X ≤ Y := by dsimp [Y]; linarith
  have hlog : log Y ≤ 1.01 * log X := by
    rw [log_mul (by norm_num : (18 / 11 : ℝ) ≠ 0) (by linarith : X ≠ 0)]
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 18 / 11)]
  have hlow : 0.9 * ((18 / 11) * X) ≤ (⌊Y⌋₊.primeCounting : ℝ) * log Y :=
    hψY.trans (Chebyshev.psi_le_primeCounting_mul_log' Y)
  have hlogpos := log_pos (by linarith : 1 < X)
  change _ ≤ ((primesIoc X Y).card : ℝ)
  rw [primesIoc_card_eq_primeCounting_sub hXY,
    Nat.cast_sub (Nat.monotone_primeCounting (Nat.floor_le_floor hXY)), div_le_iff₀ hlogpos]
  linarith only [hlow, mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) ⌊Y⌋₊.primeCounting),
    (le_div_iff₀ hlogpos).mp hπX, hX]

/-- The small rational graph prime-count input, with the graph's original endpoints. -/
theorem exists_prime_interval_lower : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    C * X / log X ≤ ((primesIoc X ((1.8 / 1.1) * X)).card : ℝ) := by
  rw [show (1.8 / 1.1 : ℝ) = 18 / 11 by norm_num]
  exact ⟨1 / 20, by norm_num, eventually_primesIoc_lower⟩

end Erdos970.MarkedSmall

#print axioms Erdos970.MarkedSmall.eventually_primesIoc_lower
#print axioms Erdos970.MarkedSmall.exists_prime_interval_lower
