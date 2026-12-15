import Submission.Stages

/-! Parameter choices for the finite padding bound. -/
namespace EP713
open Filter

private lemma scales_sq_le (t l : ℕ) : (scales t l)^2 ≤ 2^(4 + 4*t*l) := by
  unfold scales
  rw [mul_pow, ← pow_mul, show 2*t*l*2 = 4*t*l by ring, pow_add]
  exact Nat.mul_le_mul_right _ (by norm_num)

/-- With `R = 2^l`, the eighth power of the scale costs only a constant times
`R^(16*t)`, leaving at least one power of `R` to absorb all constants. -/
private lemma eventual_scale_budget (t k m : ℕ) (hm : 16*t < m) :
    ∀ᶠ l : ℕ in atTop, Budget (scales t l) k m (2^l) := by
  let A := 100 * (m : ℝ)^4 * ((entries k : ℝ) + 1)^2
  have h := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)
  filter_upwards [h.eventually_gt_atTop (A^m * (2 * 3^8))] with l hl
  let R := (2 : ℝ)^l
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  simp only [Budget, scales, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    pow_mul' (2 : ℝ) (2*t) l]
  change (A * R⁻¹)^m * (2 * (3 * R^(2*t))^8) < 1
  calc
    _ = A^m * (2 * 3^8) * R^(16*t) / R^m := by
      rw [mul_pow, inv_pow, mul_pow (3 : ℝ), ← pow_mul R (2*t) 8,
        show 2*t*8 = 16*t by ring, div_eq_mul_inv]
      ring
    _ < 1 := by
      apply (div_lt_one (by positivity)).2
      calc
        _ < R * R^(16*t) := mul_lt_mul_of_pos_right hl (by positivity)
        _ = R^(16*t + 1) := (pow_succ' _ _).symm
        _ ≤ R^m := pow_le_pow_right₀ hR hm

private lemma eventual_monomial_le (C n : ℕ) :
    ∀ᶠ l : ℕ in atTop, C * l^n ≤ 2^l := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt n
    (show (1 : ℝ) < 2 by norm_num)).const_mul (C : ℝ)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with l hl
  change (C : ℝ) * ((l : ℝ)^n / 2^l) < 1 at hl
  rw [← mul_div_assoc, div_lt_one (by positivity)] at hl
  exact_mod_cast hl.le

/-- Both `d+1` and `h+1` are bounded by linear functions of `l`, so after
removing one factor of `2^l` the cost is bounded by a fixed monomial. -/
private lemma eventual_scale_cost (t k B : ℕ) :
    ∀ᶠ l : ℕ in atTop, let d := 4 + 4*t*l
      2 * cost k B d (d*entries k + 1) (2^l) ≤ (2^l)^2 := by
  let e := 2*entries k*B + 1
  let D := 5 + 4*t
  let H := D * entries k + 2
  filter_upwards [eventually_ge_atTop 1, eventual_monomial_le (8 * (2*D)^e * H) (e+1)]
    with l hl h
  let d := 4 + 4*t*l
  have hd : d+1 ≤ D*l := by
    dsimp [d, D]
    rw [add_mul]
    omega
  have hh : d*entries k + 1 + 1 ≤ H*l := by
    calc
      _ ≤ D*l*entries k + l + l := by gcongr; omega
      _ = H*l := by dsimp [H]; ring
  have hr : 2^l + 1 ≤ 2 * 2^l := by
    have := Nat.one_le_pow l 2 (by decide)
    omega
  change 2 * ((2*(d+1))^e * (d*entries k + 1 + 1) * (2^l+1) * 2) ≤ (2^l)^2
  calc
    _ ≤ 2 * ((2*(D*l))^e * (H*l) * (2*2^l) * 2) := by gcongr
    _ = (8 * (2*D)^e * H * l^(e+1)) * 2^l := by
      rw [← mul_assoc 2 D l, mul_pow, pow_succ l]
      ring
    _ ≤ 2^l * 2^l := Nat.mul_le_mul_right _ h
    _ = _ := (sq _).symm

theorem budgetsExist : BudgetsExist := by
  intro t k m ht _hk hm
  filter_upwards [eventual_scale_budget t k m (by omega),
    eventual_scale_budget t k (m+1) (by omega),
    eventual_scale_cost t k (1000*(4*k*m+1))] with l hb hb' hc
  let d := 4 + 4*t*l
  have hd : (scales t l)^2 ≤ 2^d := scales_sq_le t l
  refine ⟨d, d*entries k + 1, hd, ?_, hb, hb', hc⟩
  calc
    ((scales t l)^2)^(entries k) ≤ (2^d)^(entries k) := Nat.pow_le_pow_left hd _
    _ = 2^(d*entries k) := (pow_mul _ _ _).symm
    _ < 2^(d*entries k + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

end EP713
