import Submission.GPY.PrincipalContour
import Submission.GPY.PrimeAsymptoticReduction
import Submission.GPY.BVViaPsi

/-!
# Logarithmic zero-free rectangles and contour scales

For `L = 1 + log(N+1)`, choose height `exp(a L^(1/64))` and left edge
`1 - 4a/sqrt L`.  The deliberately slow-growing height makes a weaker
logarithmic-power zero-free region sufficient.  Elementary exponential estimates show that the three
contour edges and the Perron truncation lose less than any fixed logarithmic
power, provided the regularized logarithmic derivative has polynomial growth
in `L`.  This file supplies only the scale analysis; zero-free rectangles
are not asserted here.
-/

open Complex Real Set Filter MeasureTheory intervalIntegral
open scoped Topology
set_option maxHeartbeats 10000000
namespace GPY.ContourScale
open GPY.ScaleBounds GPY.PerronHalf GPY.PerronUniform GPY.PrimeAsymptoticReduction

/-- The height of the finite contour. -/
noncomputable def contourHeight (a : ℝ) (N : ℕ) : ℝ :=
  Real.exp (a * logScale (N + 1) ^ (1 / 64 : ℝ))

/-- The left edge of the zero-free rectangle. -/
noncomputable def contourLeft (a : ℝ) (N : ℕ) : ℝ :=
  1 - 4 * a / Real.sqrt (logScale (N + 1))

/-- The Perron starting line. -/
noncomputable def contourRight (N : ℕ) : ℝ :=
  1 + (logScale (N + 1))⁻¹

theorem tendsto_succ_logScale :
    Tendsto (fun N : ℕ => logScale (N + 1)) atTop atTop :=
  tendsto_logScale_atTop.comp (tendsto_add_atTop_nat 1)

theorem tendsto_sqrt_succ_logScale :
    Tendsto (fun N : ℕ => Real.sqrt (logScale (N + 1))) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_succ_logScale

/-- Any positive power of the logarithm in the exponent dominates every
fixed polynomial in the logarithm. -/
theorem tendsto_log_pow_div_height (a : ℝ) (ha : 0 < a) (m : ℕ) :
    Tendsto (fun N : ℕ => logScale (N + 1) ^ m / contourHeight a N) atTop (𝓝 0) := by
  have hv : Tendsto (fun N : ℕ => logScale (N + 1) ^ (1 / 64 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 64)).comp tendsto_succ_logScale
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((64 * m : ℕ) : ℝ) a ha).comp hv
  apply h.congr'
  filter_upwards [] with N
  have hL : 0 ≤ logScale (N + 1) := by have := logScale_ge_one (N + 1); linarith
  have hp : (logScale (N + 1) ^ (1 / 64 : ℝ)) ^ (64 * m : ℕ) =
      logScale (N + 1) ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL]
    have he : (1 / 64 : ℝ) * ((64 * m : ℕ) : ℝ) = (m : ℝ) := by push_cast; ring
    rw [he, Real.rpow_natCast]
  simp only [Function.comp_def, Real.rpow_natCast, hp, contourHeight, neg_mul, Real.exp_neg]
  simp only [div_eq_mul_inv]

/-- Eventually the half cutoff has logarithm at least half the common
logarithmic scale. -/
theorem eventually_log_halfCutoff_ge :
    ∀ᶠ N : ℕ in atTop, logScale (N + 1) / 2 ≤ Real.log (halfCutoff N) := by
  filter_upwards [tendsto_succ_logScale.eventually_ge_atTop 4] with N hL
  let x := halfCutoff N
  let T : ℝ := (N + 1 : ℕ)
  have hT : 0 < T := by dsimp [T]; push_cast; have := Nat.cast_nonneg (α := ℝ) N; linarith
  have hxhalf : T / 2 ≤ x := by dsimp [T, x, halfCutoff]; push_cast; have := Nat.cast_nonneg (α := ℝ) N; linarith
  have hl := Real.log_le_log (by positivity : 0 < T / 2) hxhalf
  rw [Real.log_div hT.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hl
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  change 4 ≤ 1 + Real.log T at hL
  change (1 + Real.log T) / 2 ≤ Real.log x
  linarith

/-- All elementary size properties of the contour hold eventually. -/
theorem eventually_contour_sizes (a : ℝ) (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop,
      1 ≤ N ∧ 4 ≤ logScale (N + 1) ∧
      1 / 2 ≤ contourLeft a N ∧ contourLeft a N ≤ 1 ∧
      1 < contourRight N ∧ contourRight N ≤ 2 ∧
      contourLeft a N ≤ contourRight N ∧ 1 ≤ contourHeight a N ∧
      1 ≤ Real.log (halfCutoff N) := by
  filter_upwards [eventually_ge_atTop 1, tendsto_succ_logScale.eventually_ge_atTop 4,
    tendsto_sqrt_succ_logScale.eventually_ge_atTop (8 * a), eventually_log_halfCutoff_ge] with N hN hL hs hl
  have hL1 : 1 ≤ logScale (N + 1) := logScale_ge_one (N + 1)
  have hLp : 0 < logScale (N + 1) := by linarith
  have hsp : 0 < Real.sqrt (logScale (N + 1)) := Real.sqrt_pos.mpr hLp
  have ha0 : 0 ≤ 4 * a / Real.sqrt (logScale (N + 1)) := by positivity
  have hasmall : 4 * a / Real.sqrt (logScale (N + 1)) ≤ 1 / 2 := by
    apply (div_le_iff₀ hsp).2
    linarith
  have hinvp : 0 < (logScale (N + 1))⁻¹ := inv_pos.mpr hLp
  have hinvle : (logScale (N + 1))⁻¹ ≤ 1 := (inv_le_one₀ hLp).2 hL1
  have hheight : 1 ≤ contourHeight a N := by
    dsimp [contourHeight]
    exact Real.one_le_exp (mul_nonneg ha.le (Real.rpow_nonneg (by linarith : 0 ≤ logScale (N + 1)) _))
  simp only [contourLeft, contourRight]
  exact ⟨hN, hL, by linarith, by linarith, by linarith, by linarith,
    by linarith, hheight, by linarith⟩

/-- On the chosen left edge, the decay in `x^b` more than offsets the
height of the contour. -/
theorem eventually_left_power_height (a : ℝ) (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop,
      (halfCutoff N) ^ contourLeft a N * contourHeight a N ≤
        ((N + 1 : ℕ) : ℝ) / contourHeight a N := by
  filter_upwards [eventually_log_halfCutoff_ge, eventually_contour_sizes a ha] with N hlog hs
  let x := halfCutoff N
  let T : ℝ := (N + 1 : ℕ)
  let L := logScale (N + 1)
  let u := Real.sqrt L
  let v := L ^ (1 / 64 : ℝ)
  let H := contourHeight a N
  let b := contourLeft a N
  have hx : 0 < x := halfCutoff_pos N
  have hxT : x ≤ T := halfCutoff_le_succ N
  have hLp : 0 < L := by have := logScale_ge_one (N + 1); dsimp [L]; linarith
  have hup : 0 < u := Real.sqrt_pos.mpr hLp
  have hu2 : u ^ 2 = L := Real.sq_sqrt hLp.le
  have hfac : 0 ≤ 4 * a / u := by positivity
  have hmul := mul_le_mul_of_nonneg_left hlog hfac
  have hrel : (4 * a / u) * (L / 2) = 2 * a * u := by
    rw [← hu2]
    field_simp
    <;> ring
  have hvu : v ≤ u := by
    dsimp [v, u]
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (logScale_ge_one (N + 1)) (by norm_num)
  have hexp : -(4 * a / u) * Real.log x + a * v ≤ -a * v := by
    rw [hrel] at hmul
    have h := mul_le_mul_of_nonneg_left hvu (show 0 ≤ 2 * a by positivity)
    linarith
  have hxb : x ^ b = x * Real.exp (-(4 * a / u) * Real.log x) := by
    rw [Real.rpow_def_of_pos hx]
    have he : Real.log x * b = Real.log x + (-(4 * a / u) * Real.log x) := by
      dsimp [b, contourLeft, u, L]
      ring
    rw [he, Real.exp_add, Real.exp_log hx]
  have hH : H = Real.exp (a * v) := rfl
  change x ^ b * H ≤ T / H
  calc
    _ = x * Real.exp (-(4 * a / u) * Real.log x + a * v) := by
      rw [hxb, hH, Real.exp_add]
      ring
    _ ≤ x * Real.exp (-a * v) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hx.le
    _ = x / H := by rw [hH, neg_mul, Real.exp_neg]; ring
    _ ≤ T / H := div_le_div_of_nonneg_right hxT (Real.exp_pos _).le

/-- Simplified bound for the three contour edges, uniform in any nonnegative
supremum `M`. -/
theorem eventually_edges_le (a : ℝ) (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℝ, 0 ≤ M →
      (M * (halfCutoff N) ^ contourLeft a N / contourLeft a N) *
          (2 * contourHeight a N) +
        2 * ((M * (halfCutoff N) ^ contourRight N / contourHeight a N) *
          (contourRight N - contourLeft a N)) ≤
      (4 + 4 * Real.exp 1) * M * ((N + 1 : ℕ) : ℝ) / contourHeight a N := by
  filter_upwards [eventually_contour_sizes a ha, eventually_left_power_height a ha] with N hs hleft M hM
  let x := halfCutoff N
  let T : ℝ := (N + 1 : ℕ)
  let b := contourLeft a N
  let c := contourRight N
  let H := contourHeight a N
  have hx : 0 < x := halfCutoff_pos N
  have hT : 0 ≤ T := Nat.cast_nonneg _
  have hb : 0 < b := by dsimp [b]; linarith [hs.2.2.1]
  have hbhalf : (1 / 2 : ℝ) ≤ b := hs.2.2.1
  have hH : 0 < H := by dsimp [H]; linarith [hs.2.2.2.2.2.2.2.1]
  have hc : c - b ≤ 2 := by dsimp [c, b]; linarith [hs.2.2.2.2.2.1, hs.2.2.1]
  have hcinv : b⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ hb).2
    linarith
  have hp0 : 0 ≤ x ^ b := Real.rpow_nonneg hx.le b
  have hp : x ^ c ≤ Real.exp 1 * T := halfCutoff_rpow_le N
  have hfirst : (M * x ^ b / b) * (2 * H) ≤ 4 * M * (T / H) := by
    calc
      _ = (2 * M * (x ^ b * H)) * b⁻¹ := by ring
      _ ≤ (2 * M * (x ^ b * H)) * 2 :=
        mul_le_mul_of_nonneg_left hcinv (by positivity)
      _ ≤ 4 * M * (T / H) := by
        have h := mul_le_mul_of_nonneg_left hleft (show 0 ≤ 4 * M by positivity)
        linarith
  have hsecond : 2 * ((M * x ^ c / H) * (c - b)) ≤ 4 * M * Real.exp 1 * T / H := by
    have hA : 0 ≤ M * x ^ c / H := by positivity
    have hfirst := mul_le_mul_of_nonneg_left hc hA
    have hpow := mul_le_mul_of_nonneg_left hp hM
    have hdiv := div_le_div_of_nonneg_right hpow hH.le
    calc
      _ ≤ 2 * ((M * x ^ c / H) * 2) := mul_le_mul_of_nonneg_left hfirst (by norm_num)
      _ = 4 * (M * x ^ c / H) := by ring
      _ ≤ 4 * (M * (Real.exp 1 * T) / H) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ 4 * M * (T / H) + 4 * M * Real.exp 1 * T / H := add_le_add hfirst hsecond
    _ = _ := by ring

/-- Any fixed logarithmic power divided by the contour height is eventually
smaller than any prescribed inverse power of `logScale N`. -/
theorem eventually_logPow_div_height_le (a : ℝ) (ha : 0 < a) (m B : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      logScale (N + 1) ^ m / contourHeight a N ≤ 1 / logScale N ^ B := by
  have hsmall := (tendsto_log_pow_div_height a ha (m + B)).eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hsmall] with N hsmall
  let L := logScale (N + 1)
  let L₀ := logScale N
  let H := contourHeight a N
  have hL : 0 < L := by have := logScale_ge_one (N + 1); dsimp [L]; linarith
  have hL₀ : 0 < L₀ := by have := logScale_ge_one N; dsimp [L₀]; linarith
  have hH : 0 < H := Real.exp_pos _
  have hLL : L₀ ≤ L := GPY.CharacterConvolution.logScale_mono (Nat.le_succ N)
  have hp : L₀ ^ B ≤ L ^ B := pow_le_pow_left₀ hL₀.le hLL B
  have hlarge : L ^ (m + B) ≤ H := (div_le_one hH).mp hsmall.le
  change L ^ m / H ≤ 1 / L₀ ^ B
  apply (div_le_div_iff₀ hH (pow_pos hL₀ B)).2
  calc
    L ^ m * L₀ ^ B ≤ L ^ m * L ^ B :=
      mul_le_mul_of_nonneg_left hp (pow_nonneg hL.le _)
    _ = L ^ (m + B) := (pow_add L m B).symm
    _ ≤ 1 * H := by simpa using hlarge

/-- A polynomially bounded contour contribution has any desired logarithmic
saving, with an explicit constant. -/
theorem eventually_polyHeight_le (a : ℝ) (ha : 0 < a) (m B : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop,
      C * ((N + 1 : ℕ) : ℝ) * logScale (N + 1) ^ m / contourHeight a N ≤
        (2 * C) * (N : ℝ) / logScale N ^ B := by
  filter_upwards [eventually_logPow_div_height_le a ha m B, eventually_ge_atTop 1] with N hsmall hN
  let T : ℝ := (N + 1 : ℕ)
  let L := logScale (N + 1)
  let L₀ := logScale N
  let H := contourHeight a N
  have hT : 0 ≤ T := Nat.cast_nonneg _
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hTle : T ≤ 2 * (N : ℝ) := by dsimp [T]; push_cast; linarith
  have hscale : 0 ≤ 1 / L₀ ^ B := by
    have := logScale_ge_one N
    positivity
  calc
    _ = (C * T) * (L ^ m / H) := by ring
    _ ≤ (C * T) * (1 / L₀ ^ B) := mul_le_mul_of_nonneg_left hsmall (mul_nonneg hC hT)
    _ ≤ (C * (2 * (N : ℝ))) * (1 / L₀ ^ B) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTle hC) hscale
    _ = _ := by ring

/-- The desired main scale eventually dominates any constant. -/
theorem eventually_one_le_normalized (B : ℕ) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ (N : ℝ) / logScale N ^ B := by
  have hlim := GPY.BVViaPsi.tendsto_logScale_pow_div_rpow B 1 (by norm_num)
  have hsmall := hlim.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hsmall, eventually_ge_atTop 1] with N hsmall hN
  simp only [Real.rpow_one] at hsmall
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLpos : 0 < logScale N := by have := logScale_ge_one N; linarith
  have hpow : logScale N ^ B ≤ (N : ℝ) := (div_le_one hNpos).mp hsmall.le
  exact (le_div_iff₀ (pow_pos hLpos B)).2 (by simpa using hpow)

/-- On the chosen contour, the simple-pole truncation error is at most a
constant times `(N+1)/height`. -/
theorem eventually_poleTail_le (a : ℝ) (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop,
      2 * (halfCutoff N) ^ contourRight N /
          (Real.pi * contourHeight a N * Real.log (halfCutoff N)) ≤
        (2 * Real.exp 1) * ((N + 1 : ℕ) : ℝ) / contourHeight a N := by
  filter_upwards [eventually_contour_sizes a ha] with N hs
  let x := halfCutoff N
  let T : ℝ := (N + 1 : ℕ)
  let H := contourHeight a N
  let c := contourRight N
  have hx : 0 < x := halfCutoff_pos N
  have hH : 0 < H := by dsimp [H]; linarith [hs.2.2.2.2.2.2.2.1]
  have hlog : 1 ≤ Real.log x := hs.2.2.2.2.2.2.2.2
  have hpi : (1 : ℝ) ≤ Real.pi := by have := Real.pi_gt_three; linarith
  have hprod : 1 ≤ Real.pi * Real.log x := by
    nlinarith [mul_nonneg (show 0 ≤ Real.pi - 1 by linarith)
      (show 0 ≤ Real.log x - 1 by linarith)]
  have hden : H ≤ Real.pi * H * Real.log x := by
    have h := mul_le_mul_of_nonneg_right hprod hH.le
    nlinarith
  have hp : x ^ c ≤ Real.exp 1 * T := halfCutoff_rpow_le N
  have hnum : 0 ≤ 2 * x ^ c := by positivity
  calc
    _ ≤ (2 * x ^ c) / H := div_le_div_of_nonneg_left hnum hH hden
    _ ≤ (2 * (Real.exp 1 * T)) / H :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) hH.le
    _ = _ := by ring

#print axioms eventually_logPow_div_height_le
#print axioms eventually_polyHeight_le
#print axioms eventually_one_le_normalized
#print axioms eventually_poleTail_le
#print axioms tendsto_log_pow_div_height
#print axioms eventually_log_halfCutoff_ge
#print axioms eventually_contour_sizes
#print axioms eventually_left_power_height
#print axioms eventually_edges_le
end GPY.ContourScale
