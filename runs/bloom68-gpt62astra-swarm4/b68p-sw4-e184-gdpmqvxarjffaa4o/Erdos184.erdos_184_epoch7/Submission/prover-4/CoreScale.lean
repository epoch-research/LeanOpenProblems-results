import FormalConjecturesUtil

/-!
# Integer scale for the graph construction

`scale m` is the integer thousandth root of the graph order.  The lower power
bound and the comparison with the real degree cutoff hold for **every** `m`;
the upper power and logarithm bounds are only asserted eventually.
`eventually_scale_bounds` packages these estimates with an arbitrary minimum
scale. The final sections provide arithmetic for polynomial budgets and
exponential estimates for finite union bounds.
-/

namespace Erdos184.Core

open Filter
open scoped Topology BigOperators

/-- The integer thousandth root of the graph order. -/
def scale (m : ℕ) : ℕ := Nat.nthRoot 1000 m

/-- Exact threshold for attaining scale at least `r`. -/
theorem le_scale_iff {r m : ℕ} : r ≤ scale m ↔ r ^ 1000 ≤ m :=
  Nat.le_nthRoot_iff (by decide)

theorem scale_pow_le (m : ℕ) : scale m ^ 1000 ≤ m := le_scale_iff.mp le_rfl

set_option exponentiation.threshold 1001 in
theorem lt_succ_scale_pow (m : ℕ) : m < (scale m + 1) ^ 1000 :=
  Nat.lt_pow_nthRoot_add_one (n := 1000) (by decide) m

@[simp] theorem scale_pow (r : ℕ) : scale (r ^ 1000) = r := Nat.nthRoot_pow (by decide) r

theorem scale_mono : Monotone scale := fun m _ h ↦ le_scale_iff.mpr ((scale_pow_le m).trans h)

theorem tendsto_scale : Tendsto scale atTop atTop :=
  tendsto_atTop.2 fun r ↦ (eventually_ge_atTop (r ^ 1000)).mono fun _ hm ↦ le_scale_iff.mpr hm

set_option exponentiation.threshold 1001 in
/-- For large scales, the extra factor `r` even absorbs the factor `2^1000`
from bounding `(r+1)^1000` by `(2*r)^1000`. -/
theorem lt_scale_pow_of_large {m : ℕ} (h : 2 ^ 1000 ≤ scale m) : m < scale m ^ 1001 := by
  have h₁ : 1 ≤ scale m := Nat.one_le_two_pow.trans h
  calc
    m < (scale m + 1) ^ 1000 := lt_succ_scale_pow m
    _ ≤ (2 * scale m) ^ 1000 := by
      rw [two_mul]
      exact Nat.pow_le_pow_left (Nat.add_le_add_left h₁ _) _
    _ = 2 ^ 1000 * scale m ^ 1000 := mul_pow ..
    _ ≤ scale m * scale m ^ 1000 := Nat.mul_le_mul_right _ h
    _ = scale m ^ 1001 := (pow_succ' (scale m) 1000).symm

theorem eventually_le_scale_pow : ∀ᶠ m : ℕ in atTop, m ≤ scale m ^ 1001 :=
  (tendsto_scale.eventually_ge_atTop (2 ^ 1000)).mono fun _ h ↦ (lt_scale_pow_of_large h).le

/-- A fixed natural power is eventually strictly smaller than `2^r`. -/
theorem eventually_pow_lt_two_pow (k : ℕ) : ∀ᶠ r : ℕ in atTop, r ^ k < 2 ^ r := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt k (show (1 : ℝ) < 2 by norm_num)
  filter_upwards [h.eventually_lt_const zero_lt_one] with r hr
  have hreal : (r : ℝ) ^ k < (2 : ℝ) ^ r := (div_lt_one (by positivity)).mp hr
  exact_mod_cast hreal

theorem eventually_log2_add_one_le_scale : ∀ᶠ m : ℕ in atTop, m.log2 + 1 ≤ scale m := by
  filter_upwards [eventually_gt_atTop 0, eventually_le_scale_pow,
    tendsto_scale.eventually (eventually_pow_lt_two_pow 1001)] with m hm hupper hpow
  exact (Nat.log2_lt hm.ne').mpr (lt_of_le_of_lt hupper hpow)

/-- Choose any lower threshold on the scale together with all three natural
size estimates used to construct a `Core.Setup`. -/
theorem eventually_scale_bounds (r₀ : ℕ) : ∀ᶠ m : ℕ in atTop,
    r₀ ≤ scale m ∧ scale m ^ 1000 ≤ m ∧ m ≤ scale m ^ 1001 ∧ m.log2 + 1 ≤ scale m := by
  filter_upwards [tendsto_scale.eventually_ge_atTop r₀, eventually_le_scale_pow,
    eventually_log2_add_one_le_scale] with m hr hupper hlog
  exact ⟨hr, scale_pow_le m, hupper, hlog⟩

/-- Rounding the scale down preserves real power lower bounds, even at `m=0`. -/
theorem scale_pow_le_rpow_div (m k : ℕ) : (scale m : ℝ) ^ k ≤ (m : ℝ) ^ ((k : ℝ) / 1000) := by
  have hm : (scale m : ℝ) ^ (1000 : ℕ) ≤ m := by exact_mod_cast scale_pow_le m
  calc
    (scale m : ℝ) ^ k = ((scale m : ℝ) ^ (1000 : ℕ)) ^ ((k : ℝ) / 1000) := by
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _), ← Real.rpow_natCast (scale m) k]
      congr 1
      push_cast
      ring
    _ ≤ (m : ℝ) ^ ((k : ℝ) / 1000) := Real.rpow_le_rpow (by positivity) hm (by positivity)

theorem scale_pow_le_rpow (m : ℕ) :
    (scale m : ℝ) ^ (995 : ℕ) ≤ (m : ℝ) ^ (995 / 1000 : ℝ) := scale_pow_le_rpow_div m 995

/-- Turn a real high-degree hypothesis directly into the natural one needed
by the core at `r = scale m`. -/
theorem scale_pow_le_degree {m degree : ℕ} (h : (m : ℝ) ^ (995 / 1000 : ℝ) ≤ degree) :
    scale m ^ 995 ≤ degree := by
  exact_mod_cast (scale_pow_le_rpow m).trans h

/- Polynomial budgets. -/

/-- Transfer a lower bound `r^a ≤ m` to any smaller real power budget.
The exponent comparison `b ≤ a*q` is a pure numerical goal. -/
theorem pow_le_rpow_of_pow_le {r m a b : ℕ} {q : ℝ} (hm : r ^ a ≤ m)
    (hr : 1 ≤ r) (hq : 0 ≤ q) (h : (b : ℝ) ≤ a * q) : (r : ℝ) ^ b ≤ (m : ℝ) ^ q := calc
  (r : ℝ) ^ b = (r : ℝ) ^ (b : ℝ) := (Real.rpow_natCast ..).symm
  _ ≤ (r : ℝ) ^ ((a : ℝ) * q) := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hr) h
  _ = ((r : ℝ) ^ a) ^ q := Real.rpow_natCast_mul (Nat.cast_nonneg r) a q
  _ ≤ (m : ℝ) ^ q := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) hq

/-- Upper-bound counterpart: `m ≤ r^a` and `a*q ≤ b` give `m^q ≤ r^b`. -/
theorem rpow_le_pow_of_le_pow {r m a b : ℕ} {q : ℝ} (hm : m ≤ r ^ a)
    (hr : 1 ≤ r) (hq : 0 ≤ q) (h : (a : ℝ) * q ≤ b) : (m : ℝ) ^ q ≤ (r : ℝ) ^ b := calc
  (m : ℝ) ^ q ≤ ((r : ℝ) ^ a) ^ q := Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast hm) hq
  _ = (r : ℝ) ^ ((a : ℝ) * q) := (Real.rpow_natCast_mul (Nat.cast_nonneg r) a q).symm
  _ ≤ (r : ℝ) ^ (b : ℝ) := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hr) h
  _ = (r : ℝ) ^ b := Real.rpow_natCast ..

/-- Absorb a coefficient into a single spare power. -/
theorem const_mul_pow_le_pow {C r a b : ℕ} (hC : C ≤ r) (hab : a < b) (hr : 1 ≤ r) :
    C * r ^ a ≤ r ^ b := calc
  C * r ^ a ≤ r * r ^ a := Nat.mul_le_mul_right _ hC
  _ = r ^ (a + 1) := (pow_succ' ..).symm
  _ ≤ r ^ b := Nat.pow_le_pow_right hr hab

/-- Strict version, for reserving at least one unused neighbor. -/
theorem const_mul_pow_lt_pow {C r a b : ℕ} (hC : C < r) (hab : a < b) :
    C * r ^ a < r ^ b := by
  have hr : 0 < r := (Nat.zero_le C).trans_lt hC
  exact (Nat.mul_lt_mul_of_pos_right hC (pow_pos hr _)).trans_le
    (const_mul_pow_le_pow (le_refl r) hab hr)

/-- A product consumes the sum of the two exponents. -/
theorem pow_mul_pow_le_pow {r a b k : ℕ} (hab : a + b ≤ k) (hr : 1 ≤ r) :
    r ^ a * r ^ b ≤ r ^ k := (pow_add r a b).symm.le.trans (Nat.pow_le_pow_right hr hab)

/-- Bound a product of quantities known only by their power bounds. -/
theorem mul_le_pow_of_le_pow {x y r a b k : ℕ} (hx : x ≤ r ^ a) (hy : y ≤ r ^ b)
    (hab : a + b ≤ k) (hr : 1 ≤ r) : x * y ≤ r ^ k :=
  (Nat.mul_le_mul hx hy).trans (pow_mul_pow_le_pow hab hr)

/-- A sum of monomials of degree at most `a` fits below `r^b` if there is
one spare power and `r` bounds the sum of their coefficients. -/
theorem sum_mul_pow_le_pow {ι : Type*} (s : Finset ι) (c k : ι → ℕ) {r a b : ℕ}
    (hc : ∑ i ∈ s, c i ≤ r) (hk : ∀ i ∈ s, k i ≤ a) (hab : a < b) (hr : 1 ≤ r) :
    ∑ i ∈ s, c i * r ^ k i ≤ r ^ b := calc
  _ ≤ ∑ i ∈ s, c i * r ^ a := Finset.sum_le_sum fun i hi ↦
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr (hk i hi))
  _ = (∑ i ∈ s, c i) * r ^ a := (Finset.sum_mul ..).symm
  _ ≤ r ^ b := const_mul_pow_le_pow hc hab hr

/-- Asymptotic form: no explicit lower bound on `r` is needed. -/
theorem eventually_const_mul_pow_lt_pow (C : ℕ) {a b : ℕ} (hab : a < b) :
    ∀ᶠ r : ℕ in atTop, C * r ^ a < r ^ b :=
  (eventually_gt_atTop C).mono fun _ h ↦ const_mul_pow_lt_pow h hab

/- Exponential error terms. -/

/-- Every fixed real power is dominated by `exp(r^d/c)` for `d,c>0`. -/
theorem tendsto_rpow_mul_exp_neg_rpow_div (k : ℝ) {d c : ℝ} (hd : 0 < d) (hc : 0 < c) :
    Tendsto (fun r : ℕ ↦ (r : ℝ) ^ k * Real.exp (-(r : ℝ) ^ d / c)) atTop (𝓝 0) := by
  have hp : Tendsto (fun r : ℕ ↦ (r : ℝ) ^ d) atTop atTop :=
    (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k / d) c⁻¹ (inv_pos.mpr hc)).comp hp
  have hk : d * (k / d) = k := by field_simp
  refine h.congr fun r ↦ ?_
  change ((r : ℝ) ^ d) ^ (k / d) * Real.exp (-c⁻¹ * (r : ℝ) ^ d) = _
  rw [← Real.rpow_mul (Nat.cast_nonneg r), hk]
  congr 2
  ring

/-- Natural exponents, for estimates stated using ordinary powers. -/
theorem tendsto_pow_mul_exp_neg_pow_div (k : ℕ) {d : ℕ} {c : ℝ} (hd : 0 < d) (hc : 0 < c) :
    Tendsto (fun r : ℕ ↦ (r : ℝ) ^ k * Real.exp (-(r : ℝ) ^ d / c)) atTop (𝓝 0) := by
  simpa only [Real.rpow_natCast] using
    tendsto_rpow_mul_exp_neg_rpow_div (k : ℝ) (d := (d : ℝ)) (by exact_mod_cast hd) hc

theorem eventually_pow_mul_exp_neg_pow_div_lt_one (k : ℕ) {d : ℕ} {c : ℝ}
    (hd : 0 < d) (hc : 0 < c) :
    ∀ᶠ r : ℕ in atTop, (r : ℝ) ^ k * Real.exp (-(r : ℝ) ^ d / c) < 1 :=
  (tendsto_pow_mul_exp_neg_pow_div k hd hc).eventually_lt_const zero_lt_one

/-- Uniform finite union bound, even if the index type and family are chosen
after `r`: the number of terms need only be bounded by a fixed power. -/
theorem eventually_sum_exp_lt_of_card_le_pow (k : ℕ) {d : ℕ} {c ε : ℝ}
    (hd : 0 < d) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ {ι : Type*} (s : Finset ι) (p : ι → ℝ), s.card ≤ r ^ k →
      (∀ i ∈ s, p i ≤ Real.exp (-(r : ℝ) ^ d / c)) → ∑ i ∈ s, p i < ε := by
  filter_upwards [(tendsto_pow_mul_exp_neg_pow_div k hd hc).eventually_lt_const hε] with r h
  intro ι s p hs hp
  calc
    ∑ i ∈ s, p i ≤ (s.card : ℝ) * Real.exp (-(r : ℝ) ^ d / c) := by
      simpa only [nsmul_eq_mul] using s.sum_le_card_nsmul p _ hp
    _ ≤ (r : ℝ) ^ k * Real.exp (-(r : ℝ) ^ d / c) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (Real.exp_pos _).le
    _ < ε := h

/-- A fixed finite sum of error terms still tends to zero, allowing different
powers, rates and constant prefactors in each term. -/
theorem tendsto_sum_pow_mul_exp_neg_pow_div {ι : Type*} (s : Finset ι)
    (A : ι → ℝ) (k d : ι → ℕ) (c : ι → ℝ)
    (hd : ∀ i ∈ s, 0 < d i) (hc : ∀ i ∈ s, 0 < c i) :
    Tendsto (fun r : ℕ ↦ ∑ i ∈ s, A i * (r : ℝ) ^ k i * Real.exp (-(r : ℝ) ^ d i / c i))
      atTop (𝓝 0) := by
  have h i (hi : i ∈ s) : Tendsto
      (fun r : ℕ ↦ A i * (r : ℝ) ^ k i * Real.exp (-(r : ℝ) ^ d i / c i)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_assoc] using
      (tendsto_pow_mul_exp_neg_pow_div (k i) (hd i hi) (hc i hi)).const_mul (A i)
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum s h

/-- An entropy term with exponent `c*r^a*log r` is harmless against
`exp(-r^b/C)` when `a < b` and `b,C > 0`. -/
theorem tendsto_two_rpow_mul_exp_neg_rpow_div (c : ℝ) {a b C : ℝ}
    (hab : a < b) (hb : 0 < b) (hC : 0 < C) :
    Tendsto (fun r : ℕ ↦ (2 : ℝ) ^ (c * (r : ℝ) ^ a * Real.log r) *
      Real.exp (-(r : ℝ) ^ b / C)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun r : ℕ ↦ Real.log r / (r : ℝ) ^ (b - a)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (sub_pos.mpr hab)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hcoef : Tendsto (fun r : ℕ ↦ (Real.log 2 * c) * (Real.log r / (r : ℝ) ^ (b - a)) - C⁻¹)
      atTop (𝓝 (-C⁻¹)) := by
    simpa only [mul_zero, zero_sub] using (hlog.const_mul (Real.log 2 * c)).sub_const C⁻¹
  have hp : Tendsto (fun r : ℕ ↦ (r : ℝ) ^ b) atTop atTop :=
    (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  have hexp := hp.atTop_mul_neg (neg_lt_zero.mpr (inv_pos.mpr hC)) hcoef
  refine (Real.tendsto_exp_atBot.comp hexp).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  change Real.exp ((r : ℝ) ^ b * ((Real.log 2 * c) * (Real.log r / (r : ℝ) ^ (b - a)) - C⁻¹)) = _
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
  apply congrArg Real.exp
  rw [Real.rpow_sub hr' b a]
  field_simp [(Real.rpow_pos_of_pos hr' a).ne', (Real.rpow_pos_of_pos hr' b).ne', hC.ne']
  ring

/-- Same entropy estimate with the natural exponents used for graph sizes. -/
theorem tendsto_two_rpow_mul_exp_neg_pow_div (c : ℝ) {a b : ℕ} {C : ℝ}
    (hab : a < b) (hC : 0 < C) :
    Tendsto (fun r : ℕ ↦ (2 : ℝ) ^ (c * (r : ℝ) ^ a * Real.log r) *
      Real.exp (-(r : ℝ) ^ b / C)) atTop (𝓝 0) := by
  simpa only [Real.rpow_natCast] using tendsto_two_rpow_mul_exp_neg_rpow_div c
    (a := (a : ℝ)) (b := (b : ℝ)) (by exact_mod_cast hab)
    (by exact_mod_cast (Nat.zero_le a).trans_lt hab) hC

end Erdos184.Core
