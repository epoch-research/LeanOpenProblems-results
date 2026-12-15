import Submission.BrunTitchmarsh
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-!
# Asymptotic interval bounds for primes

The explicit Selberg-sieve inequality gives a `(2+ε)y/log y` bound uniform
in the positive starting point, for each sufficiently large interval length.
For a fixed multiplicative interval this gives a denominator `log x`, and
summation of `log p / p` yields log-coordinate bounds useful in density
arguments. The final short-log-interval result quantifies its width separately
from the (width-dependent) asymptotic threshold.
-/

open scoped BigOperators Topology
open Filter Asymptotics

noncomputable section
namespace Erdos972.BrunTitchmarsh

/-- The explicit sieve bound yields the usual asymptotic upper constant 2,
uniformly over the starting point of the interval. -/
theorem eventually_primesBetween_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ x : ℝ, 0 < x →
      (primesBetween x (x + y) : ℝ) ≤ (2 + ε) * y / Real.log y := by
  let a : ℝ := 1 / (1 + ε / 4)
  have ha0 : 0 < a := by dsimp [a]; positivity
  have ha1 : a < 1 := by
    dsimp [a]
    apply (div_lt_one (by positivity : 0 < 1 + ε / 4)).2
    linarith
  have hmaincoef : 2 / a = 2 + ε / 2 := by
    dsimp [a]
    field_simp; ring
  have hsmall : (fun y : ℝ => Real.log y ^ (4 : ℕ)) =o[atTop] fun y : ℝ => y ^ (1 - a) := by
    exact (isLittleO_log_rpow_rpow_atTop (s := 1 - a) ((4 : ℕ) : ℝ)
      (by linarith)).congr_left (fun y => Real.rpow_natCast _ 4)
  have hsmall' := hsmall.bound (show 0 < ε / 96 by positivity)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1, hsmall'] with y hy hloglarge hsmallY
  intro x hx
  have hy0 : 0 < y := by linarith
  have hylog : 0 < Real.log y := by linarith
  have hz : 1 < y ^ a := Real.one_lt_rpow hy ha0
  have hlogz : Real.log (y ^ a) = a * Real.log y := Real.log_rpow hy0 a
  have hb : (Real.log y) ^ 4 ≤ (ε / 96) * y ^ (1 - a) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hylog.le 4),
      abs_of_nonneg (Real.rpow_nonneg hy0.le _)] using hsmallY
  have hlogbase : 0 ≤ 1 + a * Real.log y := by positivity
  have hlogb : 1 + a * Real.log y ≤ 2 * Real.log y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1.le) hylog.le]
  have hp : y ^ a * y ^ (1 - a) = y := by
    rw [← Real.rpow_add hy0, add_sub_cancel, Real.rpow_one]
  have herror : 6 * y ^ a * (1 + Real.log (y ^ a)) ^ 3 ≤
      (ε / 2) * y / Real.log y := by
    apply (le_div_iff₀ hylog).2
    rw [hlogz]
    calc
      6 * y ^ a * (1 + a * Real.log y) ^ 3 * Real.log y
          ≤ 6 * y ^ a * (2 * Real.log y) ^ 3 * Real.log y := by gcongr
      _ = 48 * y ^ a * (Real.log y) ^ 4 := by ring
      _ ≤ 48 * y ^ a * ((ε / 96) * y ^ (1 - a)) := by gcongr
      _ = (ε / 2) * (y ^ a * y ^ (1 - a)) := by ring
      _ = (ε / 2) * y := by rw [hp]
  have hmain : 2 * y / Real.log (y ^ a) = (2 + ε / 2) * y / Real.log y := by
    rw [hlogz]
    calc
      2 * y / (a * Real.log y) = (2 / a) * y / Real.log y := by ring
      _ = _ := by rw [hmaincoef]
  calc
    (primesBetween x (x + y) : ℝ) ≤
        2 * y / Real.log (y ^ a) + 6 * y ^ a * (1 + Real.log (y ^ a)) ^ 3 :=
      primesBetween_le x y (y ^ a) hx hy0 hz
    _ ≤ (2 + ε / 2) * y / Real.log y + (ε / 2) * y / Real.log y := by
      rw [hmain]
      linarith [herror]
    _ = (2 + ε) * y / Real.log y := by ring

/-- A fixed multiplicative interval has the same asymptotic constant `2`,
with its denominator written as `log x`. -/
theorem eventually_primesBetween_mul_le {r ε : ℝ} (hr : 1 < r) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      (primesBetween x (r * x) : ℝ) ≤ (2 + ε) * (r - 1) * x / Real.log x := by
  let c : ℝ := r - 1
  have hc : 0 < c := by dsimp [c]; linarith
  have hc_tendsto : Tendsto (fun x : ℝ => c * x) atTop atTop :=
    tendsto_id.const_mul_atTop' hc
  let K : ℝ := |(2 + ε) * Real.log c| + 1
  have hε2 : 0 < ε / 2 := by positivity
  have hsieve := (eventually_primesBetween_le hε2).filter_mono hc_tendsto
  have hylarge := (eventually_gt_atTop (1 : ℝ)).filter_mono hc_tendsto
  filter_upwards [hsieve, hylarge, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * K / ε)] with x hs hy hx hlog
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hlogy : 0 < Real.log (c * x) := Real.log_pos hy
  have hlarge : K ≤ ε / 2 * Real.log x := by
    have h := (div_le_iff₀ hε).mp hlog
    nlinarith
  have hcompare : (2 + ε / 2) * Real.log x ≤ (2 + ε) * Real.log (c * x) := by
    rw [Real.log_mul hc.ne' hx0.ne']
    have habs := neg_abs_le ((2 + ε) * Real.log c)
    dsimp [K] at hlarge
    nlinarith
  have hfrac : (2 + ε / 2) / Real.log (c * x) ≤ (2 + ε) / Real.log x :=
    (div_le_div_iff₀ hlogy hlogx).2 hcompare
  have hscale := mul_le_mul_of_nonneg_right hfrac (le_of_lt (mul_pos hc hx0))
  have hinterval := hs x hx0
  have heq : x + c * x = r * x := by dsimp [c]; ring
  rw [heq] at hinterval
  calc
    (primesBetween x (r * x) : ℝ) ≤ (2 + ε / 2) * (c * x) / Real.log (c * x) :=
      hinterval
    _ ≤ (2 + ε) * (r - 1) * x / Real.log x := by
      dsimp [c] at hscale ⊢
      convert hscale using 1 <;> first | rfl | ring

/-- Convenient dyadic form, expressed using the cardinality of a set. -/
theorem eventually_dyadic_prime_ncard_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      (Set.ncard {p : ℕ | x ≤ p ∧ (p : ℝ) ≤ 2 * x ∧ p.Prime} : ℝ)
        ≤ (2 + ε) * x / Real.log x := by
  filter_upwards [eventually_primesBetween_mul_le (r := (2 : ℝ)) (by norm_num) hε,
    eventually_ge_atTop (0 : ℝ)] with x h hx
  rw [← primesBetween_eq_ncard (by positivity : 0 ≤ 2 * x)]
  simpa only [show (2 : ℝ) - 1 = 1 by norm_num, mul_one] using h

/-- Weighted prime mass in a closed real interval. -/
def primeLogInterval (u v : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc (Nat.ceil u) (Nat.floor v)).filter Nat.Prime,
    Real.log (p : ℝ) / (p : ℝ)

/-- The weighted prime mass of `[x, r*x]` is at most `(2+ε)(r-1)`
for every fixed `r > 1` and sufficiently large `x`. -/
theorem eventually_primeLogInterval_mul_le {r ε : ℝ} (hr : 1 < r) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, primeLogInterval x (r * x) ≤ (2 + ε) * (r - 1) := by
  filter_upwards [eventually_primesBetween_mul_le hr hε,
    eventually_ge_atTop (Real.exp 1), eventually_gt_atTop (1 : ℝ)] with x hcount hxexp hx1
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hsum : primeLogInterval x (r * x) ≤
      (primesBetween x (r * x) : ℝ) * (Real.log x / x) := by
    unfold primeLogInterval primesBetween
    calc
      (∑ p ∈ (Finset.Icc ⌈x⌉₊ ⌊r * x⌋₊).filter Nat.Prime,
          Real.log (p : ℝ) / p)
          ≤ ∑ _p ∈ (Finset.Icc ⌈x⌉₊ ⌊r * x⌋₊).filter Nat.Prime,
            Real.log x / x := by
        apply Finset.sum_le_sum
        intro p hp
        have hp' := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
        have hxp : x ≤ (p : ℝ) := Nat.ceil_le.mp hp'.1
        exact Real.log_div_self_antitoneOn hxexp (le_trans hxexp hxp) hxp
      _ = _ := by simp [nsmul_eq_mul]
  calc
    primeLogInterval x (r * x) ≤
        (primesBetween x (r * x) : ℝ) * (Real.log x / x) := hsum
    _ ≤ ((2 + ε) * (r - 1) * x / Real.log x) * (Real.log x / x) :=
      mul_le_mul_of_nonneg_right hcount (div_nonneg hlogx.le hx0.le)
    _ = (2 + ε) * (r - 1) := by field_simp

/-- Log-coordinate form: the prime mass between `exp t` and `exp(t+h)`
is at most `(2+ε) * (exp h - 1)` for large `t`. -/
theorem eventually_primeLogInterval_exp_le {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop,
      primeLogInterval (Real.exp t) (Real.exp (t + h)) ≤
        (2 + ε) * (Real.exp h - 1) := by
  have hr : 1 < Real.exp h := by simpa using Real.exp_lt_exp.mpr hh
  have hevent := (eventually_primeLogInterval_mul_le hr hε).filter_mono Real.tendsto_exp_atTop
  filter_upwards [hevent] with t ht
  simpa [Real.exp_add, mul_comm] using ht

/-- Arbitrarily close to the local density constant 2 on sufficiently short
fixed log intervals. The threshold in `t` may depend on the chosen width. -/
theorem exists_small_log_interval_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ δ →
      ∀ᶠ t : ℝ in atTop,
        primeLogInterval (Real.exp t) (Real.exp (t + h)) ≤ (2 + ε) * h := by
  let η : ℝ := ε / (4 * (2 + ε / 2))
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨min 1 η, lt_min (by norm_num) hη, ?_⟩
  intro h hh hhδ
  have hh1 : h ≤ 1 := hhδ.trans (min_le_left _ _)
  have hhη : h ≤ η := hhδ.trans (min_le_right _ _)
  have hexp : Real.exp h - 1 ≤ (1 + η) * h := by
    have habs : |h| ≤ 1 := by rw [abs_of_pos hh]; exact hh1
    have hexpbound := Real.abs_exp_sub_one_sub_id_le habs
    have hsq : h ^ 2 ≤ η * h := by nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hhη)]
    nlinarith [le_abs_self (Real.exp h - 1 - h)]
  have hηeq : (2 + ε / 2) * η = ε / 4 := by
    dsimp [η]
    field_simp
  have hcoef : (2 + ε / 2) * (1 + η) ≤ 2 + ε := by
    nlinarith [hηeq]
  filter_upwards [eventually_primeLogInterval_exp_le hh (show 0 < ε / 2 by positivity)] with t ht
  calc
    primeLogInterval (Real.exp t) (Real.exp (t + h)) ≤
        (2 + ε / 2) * (Real.exp h - 1) := ht
    _ ≤ (2 + ε / 2) * ((1 + η) * h) := by gcongr
    _ = ((2 + ε / 2) * (1 + η)) * h := by ring
    _ ≤ (2 + ε) * h := mul_le_mul_of_nonneg_right hcoef hh.le

end Erdos972.BrunTitchmarsh
#print axioms Erdos972.BrunTitchmarsh.eventually_primesBetween_le

#print axioms Erdos972.BrunTitchmarsh.eventually_primesBetween_mul_le
#print axioms Erdos972.BrunTitchmarsh.eventually_primeLogInterval_mul_le
#print axioms Erdos972.BrunTitchmarsh.eventually_primeLogInterval_exp_le

#print axioms Erdos972.BrunTitchmarsh.exists_small_log_interval_upper

#print axioms Erdos972.BrunTitchmarsh.eventually_dyadic_prime_ncard_le
