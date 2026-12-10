import FormalConjecturesUtil

/-!
# Numerical estimates for the far contribution

All tier costs are natural numbers. The analytic estimates use arbitrary real scales
`x` and `X`: the same cutoff on `X` works for every `x` and `k`. In particular one
can substitute `x = j + A` and `X = log (n + 1)` without any stage hypotheses here.
-/

namespace Erdos66.Far

open Filter

def star (k : ℕ) : ℕ := 2 ^ 14 * (k + 1) ^ 192

def width (k : ℕ) : ℕ := 4 ^ (3 * (k + 1) ^ 2)

def budget (k : ℕ) : ℕ := 20 * width k * (star k + 1) ^ 2

theorem star_pos (k : ℕ) : 0 < star k := by unfold star; positivity

theorem width_pos (k : ℕ) : 0 < width k := by unfold width; positivity

/-- The whole natural threshold, not just its leading term, is paid by `budget`. -/
theorem threshold_le_budget {W k : ℕ} (hW : W ≤ width k) :
    (2 * (2 * W * (1 + star k)) + 1) * star k ≤ budget k := by
  have h : 1 ≤ width k * (1 + star k) := Nat.mul_pos (width_pos k) (by omega)
  calc
    _ ≤ (2 * (2 * width k * (1 + star k)) + width k * (1 + star k)) * (1 + star k) :=
      Nat.mul_le_mul (Nat.add_le_add (by gcongr) h) (by omega)
    _ = 5 * width k * (star k + 1) ^ 2 := by ring
    _ ≤ budget k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 5 ≤ 20))

theorem star_le_budget (k : ℕ) : star k ≤ budget k := by
  simpa using threshold_le_budget (W := 0) (Nat.zero_le (width k))

theorem cast_star (k : ℕ) : (star k : ℝ) = 16384 * ((k : ℝ) + 1) ^ 192 := by
  simp only [star, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add_one]
  rw [show (2 : ℝ) ^ 14 = 16384 by norm_num]

/-- An elementary bound at every nonnegative `X`, including `X = 0`.
For `t = √X`, the first four Taylor terms already give `1 + t² ≤ exp t`. -/
theorem log_one_add_le_sqrt {X : ℝ} (hX : 0 ≤ X) : Real.log (1 + X) ≤ √X := by
  apply (Real.log_le_iff_le_exp (by positivity)).2
  have ht := Real.sqrt_nonneg X
  have h := Real.sum_le_exp_of_nonneg ht 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  nlinarith only [h, ht, Real.sq_sqrt hX, mul_nonneg ht (sq_nonneg (√X - 3 / 2))]

/-- Exact conversion of the gain into units of `X / star k`. -/
theorem neg_gain_eq (X : ℝ) (k : ℕ) :
    -X / (16 * ((k : ℝ) + 1) ^ 192) = -1024 * X / (star k : ℝ) := by
  rw [cast_star]
  generalize ((k : ℝ) + 1) ^ 192 = q
  ring

/-- Absorption with a positive prefactor `e` and even a real polynomial degree `p`.
Only `star k ≤ x` is needed. The two quartic inequalities bound *both* `x²` and
`(e + p + c)²` by `√X`, so their geometric mean is bounded by `√X` as well. -/
theorem mul_rpow_absorb_of_cutoff {e p c X x : ℝ} {k : ℕ}
    (he : 0 < e) (hp : 0 ≤ p) (hc : 0 ≤ c) (hcut : (e + p + c) ^ 4 ≤ X)
    (h4 : x ^ 4 ≤ X) (hs : (star k : ℝ) ≤ x) :
    e * (1 + X) ^ p * Real.exp (c * x ^ 2) * Real.exp (-X / (16 * ((k : ℝ) + 1) ^ 192)) ≤
      Real.exp (-4 * X / (star k : ℝ)) := by
  let T := e + p + c
  have hX := (show 0 ≤ x ^ 4 by positivity).trans h4
  have hx2 : x ^ 2 ≤ √X := Real.le_sqrt_of_sq_le (by simpa only [← pow_mul] using h4)
  have hT2 : T ^ 2 ≤ √X := Real.le_sqrt_of_sq_le (by simpa only [T, ← pow_mul] using hcut)
  have hs1 : (1 : ℝ) ≤ star k := by exact_mod_cast (star_pos k : 1 ≤ star k)
  have hroot : 1 ≤ √X := (one_le_pow₀ (hs1.trans hs)).trans hx2
  have he' := (Real.log_le_self he.le).trans (le_mul_of_one_le_right he.le hroot)
  have hT : T * (star k : ℝ) ≤ √X := calc
    _ ≤ T * x := mul_le_mul_of_nonneg_left hs (by dsimp [T]; positivity)
    _ ≤ √X := by nlinarith only [hx2, hT2, sq_nonneg (T - x)]
  have hover : Real.log e + Real.log (1 + X) * p + c * x ^ 2 ≤ T * √X := calc
    _ ≤ e * √X + √X * p + c * √X := add_le_add
      (add_le_add he' (mul_le_mul_of_nonneg_right (log_one_add_le_sqrt hX) hp))
      (mul_le_mul_of_nonneg_left hx2 hc)
    _ = _ := by dsimp [T]; ring
  have hscaled : (Real.log e + Real.log (1 + X) * p + c * x ^ 2) * (star k : ℝ) ≤ X := calc
    _ ≤ T * √X * (star k : ℝ) := mul_le_mul_of_nonneg_right hover (Nat.cast_nonneg _)
    _ = (T * (star k : ℝ)) * √X := by ac_rfl
    _ ≤ √X * √X := mul_le_mul_of_nonneg_right hT (Real.sqrt_nonneg _)
    _ = X := Real.mul_self_sqrt hX
  have hs0 : (0 : ℝ) < star k := zero_lt_one.trans_le hs1
  calc
    _ = Real.exp (Real.log e + Real.log (1 + X) * p + c * x ^ 2 +
          -X / (16 * ((k : ℝ) + 1) ^ 192)) := by
      simp only [Real.rpow_def_of_pos (show 0 < 1 + X by positivity), Real.exp_add, Real.exp_log he]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [neg_gain_eq, le_div_iff₀ hs0, add_mul, div_mul_cancel₀ _ hs0.ne']
      calc
        _ ≤ X + -1024 * X := add_le_add hscaled le_rfl
        _ ≤ _ := by linarith only [hX]

/-- Pointwise natural-degree form: a cutoff on the smaller scale suffices. -/
theorem absorb_of_large_x {m k : ℕ} {c x X : ℝ} (hc : 0 ≤ c)
    (hx : 1 + (m : ℝ) + c ≤ x) (h4 : x ^ 4 ≤ X) (hb : (budget k : ℝ) ≤ x) :
    (1 + X) ^ m * Real.exp (c * x ^ 2) * Real.exp (-X / (16 * ((k : ℝ) + 1) ^ 192)) ≤
      Real.exp (-4 * X / (star k : ℝ)) := by
  have hcut := (pow_le_pow_left₀ (by positivity) hx 4).trans h4
  have hs : (star k : ℝ) ≤ budget k := by exact_mod_cast star_le_budget k
  simpa only [Real.rpow_natCast, one_mul] using
    mul_rpow_absorb_of_cutoff zero_lt_one (Nat.cast_nonneg m) hc hcut h4 (hs.trans hb)

/-- One cutoff `N = (e + m + c)^4` for **all** admissible real `x` and natural `k`.
There is no additional largeness assumption on `x`. -/
theorem eventually_mul_absorb (m : ℕ) {e c : ℝ} (he : 0 < e) (hc : 0 ≤ c) :
    ∀ᶠ X : ℝ in atTop, ∀ (x : ℝ) (k : ℕ), x ^ 4 ≤ X → (budget k : ℝ) ≤ x →
      e * (1 + X) ^ m * Real.exp (c * x ^ 2) * Real.exp (-X / (16 * ((k : ℝ) + 1) ^ 192)) ≤
        Real.exp (-4 * X / (star k : ℝ)) := by
  refine eventually_atTop.2 ⟨(e + (m : ℝ) + c) ^ 4, ?_⟩
  intro X hcut x k h4 hb
  have hs : (star k : ℝ) ≤ budget k := by exact_mod_cast star_le_budget k
  simpa only [Real.rpow_natCast] using
    mul_rpow_absorb_of_cutoff he (Nat.cast_nonneg m) hc hcut h4 (hs.trans hb)

/-- The unscaled final estimate. Use `eventually_atTop.1` to extract the cutoff. -/
theorem eventually_absorb (m : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ X : ℝ in atTop, ∀ (x : ℝ) (k : ℕ), x ^ 4 ≤ X → (budget k : ℝ) ≤ x →
      (1 + X) ^ m * Real.exp (c * x ^ 2) * Real.exp (-X / (16 * ((k : ℝ) + 1) ^ 192)) ≤
        Real.exp (-4 * X / (star k : ℝ)) := by
  simpa only [one_mul] using eventually_mul_absorb m (e := 1) zero_lt_one hc

/- Turning logarithmic gaps into square-root gains. -/

/-- A lower bound on the forward log ratio bounds the square root of the reverse ratio. -/
theorem sqrt_ratio_le_exp_neg_half {a b L : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hgap : L ≤ Real.log (b / a)) : √(a / b) ≤ Real.exp (-L / 2) := by
  apply (Real.log_le_iff_le_exp (Real.sqrt_pos.mpr (div_pos ha hb))).mp
  rw [Real.log_sqrt (div_nonneg ha.le hb.le), Real.log_div ha.ne' hb.ne']
  rw [Real.log_div hb.ne' ha.ne'] at hgap
  linarith only [hgap]

/-- Homogeneous version: the independent numerator scale `Y` may even vanish. -/
theorem sqrt_mul_div_le_exp_neg_half {Y a b L : ℝ} (hY : 0 ≤ Y) (ha : 0 < a) (hb : 0 < b)
    (hgap : L ≤ Real.log (b / a)) : √(Y * a / b) ≤ √Y * Real.exp (-L / 2) := by
  rw [mul_div_assoc, Real.sqrt_mul hY]
  exact mul_le_mul_of_nonneg_left (sqrt_ratio_le_exp_neg_half ha hb hgap) (Real.sqrt_nonneg _)

private theorem half_gain (X q : ℝ) : -(X / (8 * q)) / 2 = -X / (16 * q) := by ring

/-- Homogeneous ratio estimate at the explicit tier scale. -/
theorem sqrt_mul_div_le_gain {Y a b X : ℝ} {k : ℕ} (hY : 0 ≤ Y) (ha : 0 < a) (hb : 0 < b)
    (hgap : X / (8 * ((k : ℝ) + 1) ^ 192) ≤ Real.log (b / a)) :
    √(Y * a / b) ≤ √Y * Real.exp (-X / (16 * ((k : ℝ) + 1) ^ 192)) := by
  simpa only [half_gain] using sqrt_mul_div_le_exp_neg_half hY ha hb hgap

/-- The same gain before division by the large scale; no division by `Y` is needed. -/
theorem sqrt_mul_le_sqrt_mul_gain {Y a b X : ℝ} {k : ℕ} (hY : 0 ≤ Y) (ha : 0 < a) (hb : 0 < b)
    (hgap : X / (8 * ((k : ℝ) + 1) ^ 192) ≤ Real.log (b / a)) :
    √(Y * a) ≤ √(Y * b) * Real.exp (-X / (16 * ((k : ℝ) + 1) ^ 192)) := by
  simpa only [mul_right_comm Y b a, mul_div_cancel_right₀ _ hb.ne'] using
    sqrt_mul_div_le_gain (mul_nonneg hY hb.le) ha hb hgap

/-- In particular `X` can be `log (n + 1)`; no lower bound on `X` is needed here. -/
theorem sqrt_max_div_le_gain {S C n X : ℝ} {k : ℕ} (hn : 0 < n) (hSC : 0 < max S C)
    (hgap : X / (8 * ((k : ℝ) + 1) ^ 192) ≤ Real.log (n / max S C)) :
    √(max S C / n) ≤ Real.exp (-X / (16 * ((k : ℝ) + 1) ^ 192)) := by
  simpa only [half_gain] using sqrt_ratio_le_exp_neg_half hSC hn hgap

/-- Bottom-scale gain. Taking `Y = X` gives `√(X / D) ≤ √X * exp (...)`. -/
theorem sqrt_div_le_gain {Y D X : ℝ} {k : ℕ} (hY : 0 ≤ Y) (hD : 0 < D)
    (hgap : X / (8 * ((k : ℝ) + 1) ^ 192) ≤ Real.log D) :
    √(Y / D) ≤ √Y * Real.exp (-X / (16 * ((k : ℝ) + 1) ^ 192)) := by
  simpa only [mul_one] using sqrt_mul_div_le_gain (X := X) (k := k) (a := 1) hY zero_lt_one hD
    (by simpa only [div_one] using hgap)

end Erdos66.Far
