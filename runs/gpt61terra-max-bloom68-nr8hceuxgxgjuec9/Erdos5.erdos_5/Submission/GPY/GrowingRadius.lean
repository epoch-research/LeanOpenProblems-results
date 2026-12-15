import Submission.GPY.GrowingEuler

/-!
# A slowly growing GPY frequency radius

The radius is a fixed positive power of the logarithmic scale, chosen so
that the polynomial dependence of the zeta-pole error is at most `sqrt L`.
All estimates are elementary real analysis.
-/

open Complex Real Finset Filter
open scoped Topology BigOperators
set_option maxHeartbeats 4000000
namespace GPY.GrowingRadius
open GPY.LogWindowBounds

/-- A positive integer large enough to absorb the degree-`k` pole model. -/
def radiusExponent (k : ℕ) : ℕ := 4 * (k + 1)

/-- Slowly growing scaled-frequency radius. -/
noncomputable def radius (k : ℕ) (L : ℝ) : ℝ :=
  L ^ (1 / (radiusExponent k : ℝ))

/-- Bound for the sum of the norms of two unit vertical lines. -/
noncomputable def radiusBound (k : ℕ) (L : ℝ) : ℝ := 2 * (1 + radius k L)

theorem radiusExponent_pos (k : ℕ) : 0 < radiusExponent k := by
  dsimp [radiusExponent]
  omega

theorem radius_ge_one (k : ℕ) {L : ℝ} (hL : 1 ≤ L) : 1 ≤ radius k L := by
  unfold radius
  apply Real.one_le_rpow hL
  positivity

theorem radius_pow_exponent (k : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    radius k L ^ radiusExponent k = L := by
  have hM : (radiusExponent k : ℝ) ≠ 0 := by exact_mod_cast (radiusExponent_pos k).ne'
  unfold radius
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL]
  have he : 1 / (radiusExponent k : ℝ) * (radiusExponent k : ℝ) = 1 := by field_simp
  rw [he, Real.rpow_one]

/-- The entire polynomial size of the degree-`k` pole model on this box is
at most a constant times `sqrt L`. -/
theorem radius_polynomial_le_sqrt (k : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    radius k L ^ (2 * k + 1) ≤ Real.sqrt L := by
  have hR := radius_ge_one k hL
  have hp : radius k L ^ (2 * (2 * k + 1)) ≤ radius k L ^ radiusExponent k := by
    apply pow_le_pow_right₀ hR
    dsimp [radiusExponent]
    omega
  rw [radius_pow_exponent k (by linarith)] at hp
  have he : (radius k L ^ (2 * k + 1)) ^ 2 = radius k L ^ (2 * (2 * k + 1)) := by
    rw [← pow_mul]
    congr 1
    omega
  apply (Real.le_sqrt (pow_nonneg (by linarith) _) (by linarith)).2
  simpa only [he] using hp

theorem radius_le_sqrt (k : ℕ) {L : ℝ} (hL : 1 ≤ L) : radius k L ≤ Real.sqrt L := by
  have hR := radius_ge_one k hL
  have hp : radius k L ≤ radius k L ^ (2 * k + 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hR (show 1 ≤ 2 * k + 1 by omega)
  exact hp.trans (radius_polynomial_le_sqrt k hL)

/-- Crude but uniform control of the box-dependent pole-model factor. -/
theorem radius_model_factor_le (k : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    (1 + radiusBound k L ^ 2) ^ k * (radiusBound k L + 1) ≤
      (5 * (17 : ℝ) ^ k) * Real.sqrt L := by
  let R := radius k L
  let B := radiusBound k L
  have hR : 1 ≤ R := radius_ge_one k hL
  have hB0 : 0 ≤ B := by dsimp [B, radiusBound]; linarith
  have hB : B ≤ 4 * R := by dsimp [B, radiusBound]; linarith
  have hB1 : B + 1 ≤ 5 * R := by linarith
  have hsq : 1 + B ^ 2 ≤ 17 * R ^ 2 := by
    have hBs := pow_le_pow_left₀ hB0 hB 2
    nlinarith [sq_nonneg (R - 1)]
  have hp := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 + B ^ 2 by positivity) hsq k
  have hpow : (1 + B ^ 2) ^ k ≤ (17 : ℝ) ^ k * R ^ (2 * k) := by
    calc
      _ ≤ (17 * R ^ 2) ^ k := hp
      _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm 2 k]
  have hmul := mul_le_mul hpow hB1 (by linarith : 0 ≤ B + 1)
    (by positivity : 0 ≤ (17 : ℝ) ^ k * R ^ (2 * k))
  calc
    _ ≤ ((17 : ℝ) ^ k * R ^ (2 * k)) * (5 * R) := hmul
    _ = (5 * (17 : ℝ) ^ k) * R ^ (2 * k + 1) := by rw [pow_add, pow_one]; ring
    _ ≤ (5 * (17 : ℝ) ^ k) * Real.sqrt L :=
      mul_le_mul_of_nonneg_left (radius_polynomial_le_sqrt k hL) (by positivity)

/-- The box radius divided by `L` is at most `4/sqrt L`. -/
theorem radiusBound_div_le (k : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    radiusBound k L / L ≤ 4 / Real.sqrt L := by
  have hL0 : 0 < L := by linarith
  have hsqrt : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
  have hR := radius_le_sqrt k hL
  have hsqrt1 : 1 ≤ Real.sqrt L := by
    exact (Real.le_sqrt (by norm_num) hL0.le).2 (by simpa using hL)
  have hB : radiusBound k L ≤ 4 * Real.sqrt L := by dsimp [radiusBound]; linarith
  have hfrac := div_le_div_of_nonneg_right hB hL0.le
  have heq : (4 * Real.sqrt L) / L = 4 / Real.sqrt L := by
    have hs := Real.sq_sqrt hL0.le
    field_simp
    nlinarith
  exact hfrac.trans heq.le

/-- Any power of `1+log L` is negligible compared with `sqrt L`. -/
theorem tendsto_log_one_add_pow_div_sqrt (q : ℕ) :
    Tendsto (fun L : ℝ => (1 + Real.log L) ^ q / Real.sqrt L) atTop (𝓝 0) := by
  have hsmall : Tendsto (fun L : ℝ => Real.log L ^ q / Real.sqrt L) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (q : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
    simpa only [Real.rpow_natCast, Real.sqrt_eq_rpow] using h
  have hlim : Tendsto (fun L : ℝ => (2 : ℝ) ^ q *
      (Real.log L ^ q / Real.sqrt L)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hsmall.const_mul ((2 : ℝ) ^ q)
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    exact div_nonneg (pow_nonneg (by have := Real.log_nonneg hL; linarith) _) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
      with L hL hlog
    have hb : 1 + Real.log L ≤ 2 * Real.log L := by linarith
    have hp := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + Real.log L) hb q
    have hd := div_le_div_of_nonneg_right hp (Real.sqrt_nonneg L)
    simpa only [mul_pow, mul_div_assoc] using hd

/-- The growing box remains within the local zeta neighborhood after
dividing by `L`. -/
theorem tendsto_radiusBound_div_scale (k : ℕ) :
    Tendsto (fun L : ℝ => radiusBound k L / L) atTop (𝓝 0) := by
  have hlim : Tendsto (fun L : ℝ => 4 / Real.sqrt L) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp Real.tendsto_sqrt_atTop
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using h.const_mul 4
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    have hR := radius_ge_one k hL
    exact div_nonneg (by dsimp [radiusBound]; linarith) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    exact radiusBound_div_le k hL

/-- The exact local assumptions needed for the growing-box zeta estimate
hold eventually. -/
theorem eventually_radius_zeta_range (k : ℕ) (D r : ℝ) (hD : 0 < D) (hr : 0 < r) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ radiusBound k L / L < r ∧
      2 * D * radiusBound k L ≤ L := by
  have hlim := tendsto_radiusBound_div_scale k
  have hrange := hlim.eventually_lt_const hr
  have hhalf := hlim.eventually_lt_const (show 0 < 1 / (2 * D) by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hrange, hhalf] with L hL hrange hhalf
  have hL0 : 0 < L := by linarith
  have h := (div_lt_iff₀ hL0).mp hhalf
  have h' : 2 * D * radiusBound k L < L := by
    have h2 := mul_lt_mul_of_pos_left h (show 0 < 2 * D by positivity)
    have he : (2 * D) * (1 / (2 * D) * L) = L := by field_simp
    rw [he] at h2
    nlinarith
  exact ⟨hL, hrange, h'.le⟩

#print axioms radius_pow_exponent
#print axioms radius_polynomial_le_sqrt
#print axioms radius_model_factor_le
#print axioms tendsto_log_one_add_pow_div_sqrt
#print axioms tendsto_radiusBound_div_scale
#print axioms eventually_radius_zeta_range
end GPY.GrowingRadius
