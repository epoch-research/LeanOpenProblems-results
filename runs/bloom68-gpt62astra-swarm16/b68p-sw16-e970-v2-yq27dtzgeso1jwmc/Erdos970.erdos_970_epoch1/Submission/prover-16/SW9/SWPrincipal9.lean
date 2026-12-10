import Submission.SW9.Perron9
import Submission.SW9.SWBounds9

/-!
# Principal coefficient continuation on the direct Siegel–Walfisz rectangle

The coefficients are `Λ(n) - 1` at **all** positive integers (in particular `-1` at `1`),
and are normalized to zero only at `0`. The negative logarithmic derivative and the zeta function
have the same polar part at `1`; subtracting them gives the regular formula `regularized`.
The only lower-bound input is `Far T`, at heights at least `L^(-1/1000)`.
-/

namespace Erdos970.SWPrincipal

open ArithmeticFunction Complex Filter Metric
open scoped Topology

/-- The centered principal coefficients, with the normalization required by Perron. -/
noncomputable def coeff (n : ℕ) : ℂ := if n = 0 then 0 else (vonMangoldt n : ℂ) - 1

@[simp] lemma coeff_zero : coeff 0 = 0 := by simp [coeff]

lemma coeff_of_ne_zero {n : ℕ} (hn : n ≠ 0) : coeff n = (vonMangoldt n : ℂ) - 1 :=
  if_neg hn

@[simp] lemma coeff_one : coeff 1 = -1 := by simp [coeff]

/-- Uniform coefficient majorant for `Perron.eventually_interval_le`. -/
lemma norm_coeff_le (n : ℕ) : ‖coeff n‖ ≤ 2*Real.log (2+(n:ℝ)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [coeff, Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hlog := Real.log_le_log (by linarith : 0 < (n:ℝ)) (by linarith : (n:ℝ) ≤ 2+n)
  have hone : 1 ≤ Real.log (2+(n:ℝ)) := (Real.le_log_iff_exp_le (by positivity)).mpr
    (by linarith [Real.exp_one_lt_three])
  rw [coeff, if_neg hn]
  calc _ ≤ ‖(vonMangoldt n : ℂ)‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
       _ ≤ _ := by
         rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg, norm_one]
         linarith [vonMangoldt_le_log (n := n)]

/-- After canceling the simple pole, the only possible singularities are zeros of `ζ₁`,
where `ζ₁(s) = 1 + (s-1)ζ₀(s)` is the entire completion of `(s-1)ζ(s)`. -/
noncomputable def regularized (s : ℂ) : ℂ :=
  -deriv riemannZeta₁ s / riemannZeta₁ s - riemannZeta₀ s

/-- Actual value at the removable singularity; this is not obtained by plugging `1` into
mathlib's totalized logarithmic derivative of `riemannZeta`. -/
@[simp] lemma regularized_one : regularized 1 = -2 * (Real.eulerMascheroniConstant : ℂ) := by
  rw [regularized, deriv_riemannZeta₁_one, riemannZeta₁_one, riemannZeta₀_one, div_one]; ring

lemma differentiableAt_regularized {s : ℂ} (h : riemannZeta₁ s ≠ 0) :
    DifferentiableAt ℂ regularized s :=
  ((differentiable_riemannZeta₁.deriv s).neg.div (differentiable_riemannZeta₁ s) h).sub
    (differentiable_riemannZeta₀ s)

private lemma zeta₁_ne_zero {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    riemannZeta₁ s ≠ 0 := by
  intro h
  exact hz (by rw [riemannZeta_eq_inv_sub_mul hs, h, mul_zero])

/-- Away from the pole and zeros this is exactly the ordinary centered logarithmic derivative. -/
lemma regularized_eq {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    regularized s = -deriv riemannZeta s / riemannZeta s - riemannZeta s := by
  have h₁ := zeta₁_ne_zero hs hz
  have he : -deriv riemannZeta s / riemannZeta s =
      (s - 1)⁻¹ - deriv riemannZeta₁ s / riemannZeta₁ s := by
    rw [riemannZeta_eq_inv_sub_mul hs, deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs]
    field_simp [sub_ne_zero.mpr hs, h₁]; ring
  rw [he, riemannZeta_eq_inv_sub_add hs, regularized]
  ring

/-- Ordinary (absolutely convergent) Dirichlet series identity in the right half-plane. -/
lemma regularized_eq_LSeries {s : ℂ} (hs : 1 < s.re) : regularized s = LSeries coeff s := by
  have hs₁ : s ≠ 1 := fun e ↦ by simp [e] at hs
  rw [regularized_eq hs₁ (riemannZeta_ne_zero_of_one_lt_re hs)]
  symm
  calc LSeries coeff s = LSeries ((fun n : ℕ ↦ (vonMangoldt n : ℂ)) - (1 : ℕ → ℂ)) s :=
         LSeries_congr (fun {n} hn ↦ by simp [coeff, hn]) s
       _ = _ := by rw [LSeries_sub (LSeriesSummable_vonMangoldt hs) (LSeriesSummable_one_iff.mpr hs),
                      LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, LSeries_one_eq_riemannZeta hs]

/-- On one fixed ball about `1` there is neither a zero of `ζ₁` nor any growth loss. -/
private lemma near_one : ∃ r : ℝ, 0 < r ∧ ∀ s ∈ ball (1 : ℂ) r,
    riemannZeta₁ s ≠ 0 ∧ ‖regularized s‖ ≤ ‖regularized 1‖ + 1 := by
  have hc := (differentiableAt_regularized (s := 1) (by simp)).continuousAt.norm.tendsto
  have hb : ∀ᶠ s in 𝓝 (1 : ℂ), ‖regularized s‖ < ‖regularized 1‖ + 1 :=
    hc.eventually_lt_const (by linarith)
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (riemannZeta₁_ne_zero_of_near_one.and hb)
  exact ⟨r, hr, fun s hs ↦ ⟨(h hs).1, (h hs).2.le⟩⟩

/-- Input supplied by the independent lower-bound argument. No bound at small heights
is required. -/
abbrev Far (T : ℝ) : Prop := ∀ᶠ L : ℝ in atTop,
  ∀ s ∈ Perron.rect (Perron.leftEdge L) (Perron.rightEdge L) (L^T),
    L^(-(1/1000:ℝ)) ≤ |s.im| → L^(-(3/10:ℝ)) ≤ ‖riemannZeta s‖

/-- Sharp horizontal width of Perron's box; also usable when proving `Far`. -/
lemma rect_width {L T : ℝ} (hL : 1 ≤ L) {s : ℂ}
    (hs : s ∈ Perron.rect (Perron.leftEdge L) (Perron.rightEdge L) (L^T)) :
    |s.re - 1| ≤ L^(-(1/2:ℝ)) := by
  have h₀ := zero_le_one.trans hL
  have hlo : 1 / Real.sqrt L ≤ L^(-(1/2:ℝ)) := by
    simp only [Real.sqrt_eq_rpow, Real.rpow_neg h₀, one_div, le_refl]
  have hhi : 1 / L ≤ L^(-(1/2:ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  obtain ⟨⟨ha,hc⟩, _⟩ := hs
  dsimp [Perron.leftEdge, Perron.rightEdge] at ha hc
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The two far losses have exponents `2/1000 + 3/10` and `1/1000`, both below `1/2`. -/
private lemma absorb_far {L : ℝ} (hL : 16 ≤ L) :
    2*L^(2*(1/1000:ℝ)) / L^(-(3/10:ℝ)) + 2*L^(1/1000:ℝ) ≤ L := by
  have hp : 0 < L := by linarith
  have hL₁ : 1 ≤ L := by linarith
  have hsum : 2*L^(2*(1/1000:ℝ)) / L^(-(3/10:ℝ)) = 2*L^(2*(1/1000:ℝ)+3/10) := by
    rw [Real.rpow_neg hp.le, div_inv_eq_mul, Real.rpow_add hp]; ring
  have ha := Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num : 2*(1/1000:ℝ) + 3/10 ≤ 1/2)
  have hb := Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num : (1/1000:ℝ) ≤ 1/2)
  have h4 : 4 ≤ Real.sqrt L := Real.le_sqrt_of_sq_le (by linarith)
  rw [hsum]
  calc _ ≤ 4 * Real.sqrt L := by rw [Real.sqrt_eq_rpow]; linarith
       _ ≤ Real.sqrt L * Real.sqrt L := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)
       _ = L := Real.mul_self_sqrt hp.le

private lemma far_point {s : ℂ} {L : ℝ} (hL : 16 ≤ L)
    (hsep : L^(-(1/1000:ℝ)) ≤ ‖s-1‖) (hlo : L^(-(3/10:ℝ)) ≤ ‖riemannZeta s‖)
    (hjet : ‖riemannZeta s‖ ≤ 2*L^(1/1000:ℝ) ∧
      ‖deriv riemannZeta s‖ ≤ 2*L^(2*(1/1000:ℝ))) :
    riemannZeta₁ s ≠ 0 ∧ ‖regularized s‖ ≤ L := by
  have hp : 0 < L := by linarith
  have hs := sub_ne_zero.mp (norm_pos_iff.mp ((Real.rpow_pos_of_pos hp _).trans_le hsep))
  have hz := norm_pos_iff.mp ((Real.rpow_pos_of_pos hp _).trans_le hlo)
  refine ⟨zeta₁_ne_zero hs hz, ?_⟩
  rw [regularized_eq hs hz]
  calc _ ≤ ‖-deriv riemannZeta s / riemannZeta s‖ + ‖riemannZeta s‖ := norm_sub_le _ _
       _ ≤ 2*L^(2*(1/1000:ℝ)) / L^(-(3/10:ℝ)) + 2*L^(1/1000:ℝ) := by
         rw [norm_div, norm_neg]
         exact add_le_add (div_le_div₀ (by positivity) hjet.2 (Real.rpow_pos_of_pos hp _) hlo) hjet.1
       _ ≤ L := absorb_far hL

/-- One fixed function works on every sufficiently large rectangle, including its boundary. -/
theorem regularized_continuation (T : ℝ) (hT : 0 < T) (far : Far T) :
    ∀ᶠ L : ℝ in atTop, Perron.Continuation coeff regularized L T := by
  obtain ⟨r, hr, hball⟩ := near_one
  have hsmall := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/1000:ℝ))).eventually_lt_const
    (by positivity : 0 < r/2)
  filter_upwards [far, SWBounds.eventually_zeta_separated hT (by norm_num : 0 < (1/1000:ℝ)),
    hsmall, eventually_ge_atTop (16:ℝ), eventually_ge_atTop (‖regularized 1‖ + 1)]
    with L hf hjet hsmall hL hM
  have hL₁ : 1 ≤ L := by linarith
  have hpt (s : ℂ) (hs : s ∈ Perron.rect (Perron.leftEdge L) (Perron.rightEdge L) (L^T)) :
      riemannZeta₁ s ≠ 0 ∧ ‖regularized s‖ ≤ L := by
    have hw := rect_width hL₁ hs
    have hstrip := hw.trans (Real.rpow_le_rpow_of_exponent_le hL₁
      (by norm_num : -(1/2:ℝ) ≤ -(1/20:ℝ)))
    by_cases hfar : L^(-(1/1000:ℝ)) ≤ |s.im|
    · have hsep : L^(-(1/1000:ℝ)) ≤ ‖s-1‖ := hfar.trans (by
        simpa only [sub_im, one_im, sub_zero] using Complex.abs_im_le_norm (s-1))
      exact far_point hL hsep (hf s hs hfar) (hjet s hstrip (abs_le.mpr hs.2) hsep)
    · have hre := hw.trans (Real.rpow_le_rpow_of_exponent_le hL₁
          (by norm_num : -(1/2:ℝ) ≤ -(1/1000:ℝ)))
      have hdist : ‖s-1‖ ≤ |s.re-1| + |s.im| := by
        simpa only [sub_re, one_re, sub_im, one_im, sub_zero] using Complex.norm_le_abs_re_add_abs_im (s-1)
      have hmem : s ∈ ball (1 : ℂ) r := by
        rw [mem_ball, dist_eq_norm]; linarith [lt_of_not_ge hfar]
      exact ⟨(hball s hmem).1, (hball s hmem).2.trans hM⟩
  refine ⟨fun s hs ↦ (differentiableAt_regularized (hpt s hs).1).differentiableWithinAt,
    fun s hs ↦ (hpt s hs).2, fun t _ ↦ regularized_eq_LSeries ?_⟩
  simp [Perron.rightEdge, show 0 < L by linarith]

/-- Principal branch of direct Siegel–Walfisz coefficient continuation. -/
theorem continuation (T : ℝ) (hT : 0 < T)
    (far : ∀ᶠ L : ℝ in atTop, ∀ s ∈ Perron.rect (Perron.leftEdge L) (Perron.rightEdge L) (L^T),
      L^(-(1/1000:ℝ)) ≤ |s.im| → L^(-(3/10:ℝ)) ≤ ‖riemannZeta s‖) :
    ∀ᶠ L : ℝ in atTop, ∃ F : ℂ → ℂ, Perron.Continuation
      (fun n : ℕ ↦ if n = 0 then 0 else (ArithmeticFunction.vonMangoldt n : ℂ) - 1) F L T :=
  (regularized_continuation T hT far).mono fun _ h ↦ ⟨regularized, h⟩

/-- Prefix estimates at all endpoints sharing the scale `L`. -/
theorem eventually_sum_le_scale (A T : ℝ) (hA : 0 < A) (hT : 4*A+30 ≤ T) (far : Far T) :
    ∀ᶠ L : ℝ in atTop, ∀ x ∈ Set.Icc (Real.exp (L/2)) (Real.exp (2*L)),
      ‖∑ n ∈ Finset.range (⌊x⌋₊+1), coeff n‖ ≤ x/(2*L^A) := by
  filter_upwards [regularized_continuation T (by linarith) far, Perron.eventually_sum_le_scale A hA]
    with L hF hP using hP T hT coeff regularized coeff_zero norm_coeff_le hF

/-- Interval form for the actual `Λ(n) - 1` coefficients. Every `n` in `(⌊u⌋,⌊v⌋]`
is positive, so the zero normalization is absent from the conclusion. -/
theorem eventually_interval_le (A T : ℝ) (hA : 0 < A) (hT : 4*A+30 ≤ T) (far : Far T) :
    ∀ᶠ L : ℝ in atTop, ∀ u v : ℝ, Real.exp (L/2) ≤ u → u ≤ v → v ≤ Real.exp (2*L) →
      ‖∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, ((vonMangoldt n : ℂ) - 1)‖ ≤ v/L^A := by
  filter_upwards [regularized_continuation T (by linarith) far, Perron.eventually_interval_le A hA]
    with L hF hP
  intro u v hu huv hv
  have he : ∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, coeff n =
      ∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, ((vonMangoldt n : ℂ) - 1) :=
    Finset.sum_congr rfl fun n hn ↦
      coeff_of_ne_zero (Nat.ne_of_gt ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hn).1))
  rw [← he]
  exact hP T hT coeff regularized coeff_zero norm_coeff_le hF u v hu huv hv

/-- Real absolute-value version of the interval estimate. -/
theorem eventually_interval_abs_le (A T : ℝ) (hA : 0 < A) (hT : 4*A+30 ≤ T) (far : Far T) :
    ∀ᶠ L : ℝ in atTop, ∀ u v : ℝ, Real.exp (L/2) ≤ u → u ≤ v → v ≤ Real.exp (2*L) →
      |∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, (vonMangoldt n - 1)| ≤ v/L^A := by
  filter_upwards [eventually_interval_le A T hA hT far] with L hL
  intro u v hu huv hv
  have he : ((∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, (vonMangoldt n - 1) : ℝ) : ℂ) =
      ∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, ((vonMangoldt n : ℂ) - 1) := by push_cast; rfl
  simpa only [← he, Complex.norm_real, Real.norm_eq_abs] using hL u v hu huv hv

end Erdos970.SWPrincipal
