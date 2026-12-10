import Mathlib

/-!
# Bounded multiplicative gaps between primes in a reduced residue class

We use the boundary values of the pole-subtracted Dirichlet series from
`Mathlib.NumberTheory.LSeries.PrimesInAP`. The nonprime contribution is absolutely
summable on the boundary, so it may be subtracted first.

The test window on the positive frequency half-axis is `W(t) = 1 + t - 5t² + 3t³`
on `[0,1]`. Its cosine transform `K` is nonpositive for `|x|` large: integration
by parts twice gives `x² K(x) = -1 - ∫₀¹ W''(t) cos(xt) dt`. Multiplication by
`cos(ut)` tests the prime series against `(K(u-log n) + K(u+log n))/2`.

For fixed `u` the real part of the pole is a Poisson kernel, contributing
`π/(2φ(q))` as the damping goes to zero. As `u` increases, the boundary remainder
tends to zero by Riemann--Lebesgue. Positivity therefore forces some prime with
`|u - log p| < R`. The sign of `K` avoids an estimate for the mass of spatial tails.
-/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology FourierTransform

namespace APGap

/-- The (unnormalised) cosine transform of a window on `[0,1]`. -/
def cosWindow (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, f t * Real.cos (x * t)

/-- Riemann--Lebesgue, restricted to the cosine transform on `[0,1]`. -/
lemma cosWindow_tendsto {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (cosWindow f) atTop (𝓝 0) := by
  let g : ℝ → ℂ := (Ioc (0 : ℝ) 1).indicator (fun t ↦ (f t : ℂ))
  have hfreq : Tendsto (fun x : ℝ ↦ x / (2 * Real.pi)) atTop (cocompact ℝ) :=
    ((tendsto_id (α := ℝ)).atTop_div_const (by positivity : 0 < 2 * Real.pi)).mono_right
      atTop_le_cocompact
  have h := Complex.continuous_re.continuousAt.tendsto.comp
    ((Real.zero_at_infty_fourier g).comp hfreq)
  change Tendsto (fun x : ℝ ↦ (𝓕 g (x / (2 * Real.pi))).re) atTop (𝓝 0) at h
  refine h.congr fun x ↦ ?_
  rw [Real.fourier_real_eq_integral_exp_smul, cosWindow, intervalIntegral.integral_of_le zero_le_one]
  let E (t : ℝ) := Complex.exp (((-(x * t) : ℝ) : ℂ) * Complex.I)
  have he : (fun v : ℝ ↦ Complex.exp ((↑(-2 * Real.pi * v * (x / (2 * Real.pi))) : ℂ) * Complex.I) • g v) =
      (Ioc (0 : ℝ) 1).indicator (fun t ↦ E t * (f t : ℂ)) := by
    funext t
    have hx : -2 * Real.pi * t * (x / (2 * Real.pi)) = -(x * t) := by
      field_simp
    rw [hx]
    by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [g, ht, E]
  rw [he, integral_indicator measurableSet_Ioc]
  have hI : IntegrableOn (fun t ↦ E t * (f t : ℂ)) (Ioc 0 1) := by
    apply Continuous.integrableOn_Ioc
    dsimp [E]; fun_prop
  rw [← RCLike.re_to_complex, ← integral_re hI]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  change (E t * ↑(f t)).re = _
  rw [Complex.mul_re]; simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [show (E t).re = Real.cos (x*t) by dsimp only [E]; rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg], mul_comm]

/-- An even frequency window (specified on its positive half). It is `1` at zero,
with positive right derivative there, and vanishes to second order at one. -/
def window (t : ℝ) : ℝ := 1 + t - 5 * t ^ 2 + 3 * t ^ 3

@[fun_prop] lemma window_cont : Continuous window := by unfold window; fun_prop
@[simp] lemma window_zero : window 0 = 1 := by norm_num [window]

/-- The cosine transform of the window is nonpositive away from a fixed interval. -/
lemma window_localizes : ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, R ≤ |x| → cosWindow window x ≤ 0 := by
  let g (t : ℝ) := 1 - 10 * t + 9 * t ^ 2
  let h (t : ℝ) := -10 + 18 * t
  have dg (t : ℝ) : HasDerivAt window (g t) t := by
    convert! ((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).sub
      (((hasDerivAt_id t).pow 2).const_mul 5)).add (((hasDerivAt_id t).pow 3).const_mul 3)) using 1;
      simp [g]; ring
  have dh (t : ℝ) : HasDerivAt g (h t) t := by
    convert! (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 10)).add
      (((hasDerivAt_id t).pow 2).const_mul 9)) using 1; simp [h]; ring
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hh : Continuous h := by dsimp [h]; fun_prop
  have key (x : ℝ) : x ^ 2 * cosWindow window x = -1 - cosWindow h x := by
    have hs (t : ℝ) : HasDerivAt (fun t : ℝ ↦ Real.sin (x*t)) (x * Real.cos (x*t)) t := by
      convert! ((hasDerivAt_id t).const_mul x).sin using 1; simp; ring
    have hc (t : ℝ) : HasDerivAt (fun t : ℝ ↦ Real.cos (x*t)) (-x * Real.sin (x*t)) t := by
      convert! ((hasDerivAt_id t).const_mul x).cos using 1; simp; ring
    have A := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1) window_cont.continuousOn (by fun_prop)
      (fun t _ ↦ dg t) (fun t _ ↦ hs t) (hg.intervalIntegrable ..)
      ((by fun_prop : Continuous (fun t : ℝ ↦ x * Real.cos (x*t))).intervalIntegrable ..)
    have B := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1) hg.continuousOn (by fun_prop)
      (fun t _ ↦ dh t) (fun t _ ↦ hc t) (hh.intervalIntegrable ..)
      ((by fun_prop : Continuous (fun t : ℝ ↦ -x * Real.sin (x*t))).intervalIntegrable ..)
    have h1 : window 1 = 0 := by norm_num [window]
    have hg1 : g 1 = 0 := by norm_num [g]
    have hg0 : g 0 = 1 := by norm_num [g]
    simp only [h1, hg1, hg0, window_zero, mul_one, mul_zero, Real.sin_zero, Real.cos_zero,
      zero_mul, sub_zero, zero_sub] at A B
    simp_rw [mul_left_comm (window _) x, intervalIntegral.integral_const_mul] at A
    simp_rw [mul_left_comm (g _) (-x), intervalIntegral.integral_const_mul] at B
    unfold cosWindow
    linear_combination x * A + B
  have hv := (cosWindow_tendsto hh).eventually_const_lt (by norm_num : (-1:ℝ) < 0)
  obtain ⟨r, hr⟩ := eventually_atTop.1 hv
  refine ⟨max r 1, lt_of_lt_of_le zero_lt_one (le_max_right ..), fun x hx ↦ ?_⟩
  have he (f : ℝ → ℝ) : cosWindow f |x| = cosWindow f x := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · simp [cosWindow, abs_of_nonpos h, neg_mul, Real.cos_neg]
  have H := hr |x| ((le_max_left ..).trans hx)
  rw [he] at H
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  exact nonpos_of_mul_nonpos_right (by linarith [key x] : x^2 * cosWindow window x ≤ 0) (sq_pos_of_ne_zero hx0)

/-- The real part of the pole is a Poisson kernel: on the positive half of the
frequency window it converges to half the mass at zero. -/
lemma pole_window_limit {F : ℝ → ℝ} (hF : Continuous F) (hd : DifferentiableAt ℝ F 0) :
    Tendsto (fun σ : ℝ ↦ ∫ t in (0:ℝ)..1, F t * (σ / (σ^2+t^2)))
      (𝓝[>] 0) (𝓝 (F 0 * (Real.pi / 2))) := by
  let D := dslope F 0
  have hD : Continuous D := continuousOn_univ.mp <|
    (continuousOn_dslope (univ_mem : (univ : Set ℝ) ∈ 𝓝 0)).2 ⟨hF.continuousOn, hd⟩
  have hsplit (t : ℝ) : t * D t = F t - F 0 := by simpa [D] using sub_smul_dslope F 0 t
  let err (σ t : ℝ) := D t * (t * σ / (σ^2 + t^2))
  have hec {σ : ℝ} (hs : 0 < σ) : Continuous (err σ) := by
    dsimp [err]; fun_prop (disch := intro t; positivity)
  have herr : Tendsto (fun σ : ℝ ↦ ∫ t in (0:ℝ)..1, err σ t) (𝓝[>] 0) (𝓝 0) := by
    conv_rhs => rw [← intervalIntegral.integral_zero (a := (0 : ℝ)) (b := 1) (μ := volume) (E := ℝ)]
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖D t‖)
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with σ hs
      exact (hec hs).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with σ hs
      refine .of_forall (fun t ht ↦ ?_)
      have ht0 : 0 ≤ t := by simpa using (show (min (0:ℝ) 1) < t from ht.1).le
      have hs0 : 0 < σ := hs
      have hbd : |t * σ / (σ^2+t^2)| ≤ 1 := by
        rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
        nlinarith [sq_nonneg (t-σ), sq_nonneg t, sq_nonneg σ]
      simpa only [err, norm_mul, Real.norm_eq_abs, mul_one] using mul_le_mul_of_nonneg_left hbd (norm_nonneg (D t))
    · exact hD.norm.intervalIntegrable ..
    · refine .of_forall (fun t ht ↦ ?_)
      have ht0 : 0 < t := by simpa using (show (min (0:ℝ) 1) < t from ht.1)
      have : ContinuousAt (fun σ : ℝ ↦ err σ t) 0 := by
        dsimp [err]; fun_prop (disch := positivity)
      simpa [err] using this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hc : Tendsto (fun σ : ℝ ↦ (F 0) * Real.arctan (1 / σ)) (𝓝[>] 0) (𝓝 (F 0 * (Real.pi/2))) := by
    simpa only [one_div, Function.comp_apply] using tendsto_const_nhds.mul
      ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp tendsto_inv_nhdsGT_zero)
  apply Tendsto.congr' (f₁ := fun σ : ℝ ↦ F 0 * Real.arctan (1/σ) + ∫ t in (0:ℝ)..1, err σ t)
  swap
  · simpa using hc.add herr
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with σ hs
    have hs0 : 0 < σ := hs
    have hp : Continuous (fun t : ℝ ↦ F 0 * (σ / (σ^2+t^2))) := by
      fun_prop (disch := intro t; positivity)
    have hpc : F 0 * Real.arctan (1 / σ) = ∫ t in (0:ℝ)..1, F 0 * (σ / (σ^2+t^2)) := by
      rw [intervalIntegral.integral_const_mul, integral_div_sq_add_sq]; simp
    rw [hpc, ← intervalIntegral.integral_add (hp.intervalIntegrable ..) ((hec hs0).intervalIntegrable ..)]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [err]
    linear_combination (norm := ring_nf) (σ / (σ^2+t^2)) * hsplit t

/-- A symmetric frequency test of a damped Dirichlet series on its line of
absolute convergence. -/
def smoothed (b : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, (window t * Real.cos (u*t)) * (∑' n : ℕ, b n * Real.cos (t * Real.log n))

lemma smoothed_eq (b : ℕ → ℝ) (hb : Summable b) (hb0 : ∀ n, 0 ≤ b n) (u : ℝ) :
    smoothed b u = ∑' n : ℕ, b n * ((cosWindow window (u - Real.log n) +
      cosWindow window (u + Real.log n)) / 2) := by
  let F (n : ℕ) (t : ℝ) := (window t * Real.cos (u*t)) * (b n * Real.cos (t * Real.log n))
  have hsum : HasSum (fun n ↦ ∫ t in (0:ℝ)..1, F n t) (smoothed b u) := by
    unfold smoothed
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun n t ↦ ‖window t‖ * b n)
    · intro n
      exact (show Continuous (F n) by dsimp [F]; fun_prop).aestronglyMeasurable
    · intro n; filter_upwards with t _
      simp only [F, norm_mul, Real.norm_of_nonneg (hb0 n)]
      calc
        _ ≤ (‖window t‖ * 1) * (b n * 1) := by
          gcongr <;> first | exact Real.abs_cos_le_one _ | positivity [hb0 n]
        _ = _ := by ring
    · exact .of_forall fun t _ ↦ hb.mul_left _
    · simp_rw [tsum_mul_left]
      exact (window_cont.norm.mul continuous_const).intervalIntegrable ..
    · refine .of_forall fun t _ ↦ HasSum.mul_left _ (Summable.hasSum ?_)
      exact hb.of_norm_bounded fun n ↦ by
        simpa only [norm_mul, Real.norm_of_nonneg (hb0 n), Real.norm_eq_abs] using
          mul_le_of_le_one_right (hb0 n) (Real.abs_cos_le_one (t * Real.log n))
  refine hsum.tsum_eq.symm.trans (tsum_congr fun n ↦ ?_)
  let y := Real.log (n:ℝ)
  let f (x t : ℝ) := window t * Real.cos (x*t)
  have hf (x : ℝ) : Continuous (f x) := window_cont.mul (by fun_prop)
  have he (t : ℝ) : F n t = b n * ((f (u-y) t + f (u+y) t) / 2) := by
    simp only [F, f, y, add_mul, sub_mul, Real.cos_add, Real.cos_sub, mul_comm t (Real.log _)]
    ring
  simp_rw [he, intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
    intervalIntegral.integral_add ((hf _).intervalIntegrable ..) ((hf _).intervalIntegrable ..)]
  rfl

open ArithmeticFunction.vonMangoldt
variable {q : ℕ} (a : ZMod q)

/-- Damped prime weight; this is positive only on primes in the chosen class. -/
def weight (σ : ℝ) (n : ℕ) : ℝ :=
  (if n.Prime then residueClass a n else 0) / (n : ℝ) ^ (1 + σ)

private def otherWeight (σ : ℝ) (n : ℕ) : ℝ :=
  (if n.Prime then 0 else residueClass a n) / (n : ℝ) ^ (1 + σ)

lemma weight_nonneg (σ : ℝ) (n : ℕ) : 0 ≤ weight a σ n := by
  unfold weight; split_ifs <;> positivity [residueClass_nonneg a n]

lemma weight_summable {σ : ℝ} (hs : 0 < σ) : Summable (weight a σ) := by
  have hsum := LSeries.summable_real_of_abscissaOfAbsConv_lt (f := residueClass a)
    ((abscissaOfAbsConv_residueClass_le_one a).trans_lt
      (show (1 : EReal) < ((1 + σ : ℝ) : EReal) by exact_mod_cast (by linarith : 1 < 1 + σ)))
  exact hsum.of_nonneg_of_le (weight_nonneg a σ) (fun n ↦ by
    unfold weight; split_ifs <;> simp; positivity [residueClass_nonneg a n])

private lemma otherWeight_nonneg (σ : ℝ) (n : ℕ) : 0 ≤ otherWeight a σ n := by
  unfold otherWeight; split_ifs <;> positivity [residueClass_nonneg a n]

private lemma otherWeight_le {σ : ℝ} (hs : 0 ≤ σ) (n : ℕ) : otherWeight a σ n ≤ otherWeight a 0 n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [otherWeight]
  dsimp [otherWeight]
  gcongr
  · split_ifs <;> positivity [residueClass_nonneg a n]
  · exact_mod_cast hn

private lemma otherWeight_summable : Summable (otherWeight a 0) := by
  unfold otherWeight
  simpa only [add_zero, Real.rpow_one] using summable_residueClass_non_primes_div a

variable [NeZero q]

/-- Prime-series boundary remainder, extended to negative real displacements by
clamping the real part to zero. The nonprime terms are absolutely summable already
on the boundary. -/
def boundary (v : ℝ × ℝ) : ℝ :=
  (LFunctionResidueClassAux a ((1 + max v.1 0 : ℝ) + (v.2 : ℂ) * Complex.I)).re -
    ∑' n : ℕ, otherWeight a (max v.1 0) n * Real.cos (v.2 * Real.log n)

lemma boundary_cont : Continuous (boundary a) := by
  apply Continuous.sub
  · apply Complex.continuous_re.comp
    apply (continuousOn_LFunctionResidueClassAux a).comp_continuous
    · fun_prop
    · intro v; simp [Complex.add_re]
  · refine continuous_tsum (u := otherWeight a 0) ?_ (otherWeight_summable a) ?_
    · intro n
      rcases n.eq_zero_or_pos with rfl | hn
      · simp [otherWeight]; exact continuous_const
      · have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
        unfold otherWeight
        fun_prop (disch := first | intro v; positivity | positivity | exact hn0.ne' | exact hn0)
    · intro n v
      calc
        _ = otherWeight a (max v.1 0) n * |Real.cos (v.2 * Real.log n)| := by
          rw [norm_mul, Real.norm_of_nonneg (otherWeight_nonneg ..), Real.norm_eq_abs]
        _ ≤ otherWeight a (max v.1 0) n := mul_le_of_le_one_right (otherWeight_nonneg ..) (Real.abs_cos_le_one _)
        _ ≤ _ := otherWeight_le a (le_max_right ..) _

omit [NeZero q] in
private lemma term_re (σ t : ℝ) (n : ℕ) :
    (LSeries.term (fun n ↦ (residueClass a n : ℂ)) ((1+σ : ℝ) + (t:ℂ)*Complex.I) n).re =
      residueClass a n / (n:ℝ)^(1+σ) * Real.cos (t * Real.log n) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [LSeries.term_of_ne_zero hn.ne', Complex.cpow_add _ _ hnC,
    div_mul_eq_div_div, ← Complex.ofReal_natCast n, ← Complex.ofReal_cpow n.cast_nonneg,
    ← Complex.ofReal_div, Complex.cpow_def_of_ne_zero (by exact_mod_cast hn0),
    ← Complex.ofReal_log n.cast_nonneg, div_eq_mul_inv, ← Complex.exp_neg]
  have he : -((Real.log n : ℂ) * (↑t * Complex.I)) = (↑(-(t * Real.log n)) : ℂ) * Complex.I := by push_cast; ring
  rw [he, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- The real part of the prime L-series is the sum of a continuous function
and the real part of the pole. -/
lemma cosine_series_eq (ha : IsUnit a) {σ : ℝ} (hs : 0 < σ) (t : ℝ) :
    (∑' n : ℕ, weight a σ n * Real.cos (t * Real.log n)) =
      boundary a (σ,t) + (q.totient : ℝ)⁻¹ * (σ / (σ^2 + t^2)) := by
  let z : ℂ := (1+σ : ℝ) + (t : ℂ)*Complex.I
  have hz : 1 < z.re := by simp [z, Complex.add_re, hs]
  have hsum : LSeriesSummable (fun n ↦ (residueClass a n : ℂ)) z :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re <| (abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast hz)
  have he := congrArg Complex.re (eqOn_LFunctionResidueClassAux ha (show z ∈ {s : ℂ | 1 < s.re} from hz))
  rw [Complex.sub_re, LSeries, Complex.re_tsum hsum] at he
  simp_rw [show ∀ n, (LSeries.term (fun n ↦ (residueClass a n : ℂ)) z n).re = _ from term_re a σ t] at he
  have hp : ((q.totient : ℂ)⁻¹ / (z - 1)).re = (q.totient : ℝ)⁻¹ * (σ / (σ^2 + t^2)) := by
    rw [show z - 1 = (σ:ℂ)+(t:ℂ)*Complex.I by dsimp [z]; push_cast; ring,
      ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.div_re, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, sq, mul_div_assoc]
  rw [hp] at he
  have hcos {w : ℕ → ℝ} (hw : Summable w) (hw0 : ∀ n, 0 ≤ w n) : Summable (fun n ↦ w n * Real.cos (t * Real.log n)) :=
    hw.of_norm_bounded fun n ↦ by
      simpa only [norm_mul, Real.norm_of_nonneg (hw0 n), Real.norm_eq_abs] using
        mul_le_of_le_one_right (hw0 n) (Real.abs_cos_le_one (t * Real.log n))
  have ho := (otherWeight_summable a).of_nonneg_of_le (otherWeight_nonneg a σ) (otherWeight_le a hs.le)
  have hsplit : (∑' n : ℕ, residueClass a n / (n:ℝ)^(1+σ) * Real.cos (t * Real.log n)) =
      (∑' n : ℕ, weight a σ n * Real.cos (t * Real.log n)) +
      ∑' n : ℕ, otherWeight a σ n * Real.cos (t * Real.log n) := by
    rw [← (hcos (weight_summable a hs) (weight_nonneg a σ)).tsum_add (hcos ho (otherWeight_nonneg a σ))]
    refine tsum_congr (fun n ↦ ?_)
    by_cases hn : n.Prime <;> simp [weight, otherWeight, hn]
  rw [hsplit] at he
  simpa only [boundary, max_eq_left hs.le, z] using (by linarith :
    (∑' n : ℕ, weight a σ n * Real.cos (t * Real.log n)) = (LFunctionResidueClassAux a z).re -
    (∑' n : ℕ, otherWeight a σ n * Real.cos (t * Real.log n)) + (q.totient : ℝ)⁻¹ * (σ / (σ^2 + t^2)))

/-- First let the damping tend to zero, with the spatial translate `u` fixed. -/
lemma smoothed_limit (ha : IsUnit a) (u : ℝ) :
    Tendsto (fun σ : ℝ ↦ smoothed (weight a σ) u) (𝓝[>] 0)
      (𝓝 (cosWindow (fun t ↦ window t * boundary a (0,t)) u + (q.totient : ℝ)⁻¹ * (Real.pi / 2))) := by
  let F (t : ℝ) := window t * Real.cos (u*t)
  have hF : Continuous F := window_cont.mul (by fun_prop)
  have hdF : DifferentiableAt ℝ F 0 := by dsimp [F, window]; fun_prop
  have hB : Continuous (fun σ : ℝ ↦ ∫ t in (0:ℝ)..1, F t * boundary a (σ,t)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact (hF.comp continuous_snd).mul (boundary_cont a)
  have hB' := hB.continuousAt (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hP := (pole_window_limit hF hdF).const_mul ((q.totient:ℝ)⁻¹)
  have hlim := hB'.add hP
  have hzero : F 0 = 1 := by simp [F]
  have hzeroB : (∫ t in (0:ℝ)..1, F t * boundary a (0,t)) = cosWindow (fun t ↦ window t * boundary a (0,t)) u := by
    apply intervalIntegral.integral_congr; intro t _; dsimp [F]; ring
  rw [hzeroB, hzero, one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with σ hs
  have hs0 : 0 < σ := hs
  have hp : Continuous (fun t : ℝ ↦ F t * (σ / (σ^2+t^2))) := hF.mul (by fun_prop (disch := intro t; positivity))
  have hb : Continuous (fun t : ℝ ↦ F t * boundary a (σ,t)) := hF.mul ((boundary_cont a).comp₂ continuous_const continuous_id)
  have hcp : Continuous (fun t : ℝ ↦ (q.totient:ℝ)⁻¹ * (F t * (σ / (σ^2+t^2)))) := continuous_const.mul hp
  simp only [smoothed, cosine_series_eq a ha hs0]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    (hb.intervalIntegrable ..) (hcp.intervalIntegrable ..)]
  apply intervalIntegral.integral_congr; intro t _; dsimp [F]; ring

/-- Then send `u` to infinity: Riemann--Lebesgue kills the boundary remainder,
leaving a strictly positive pole contribution. -/
lemma eventually_smoothed_pos (ha : IsUnit a) :
    ∀ᶠ u : ℝ in atTop, ∃ σ : ℝ, 0 < σ ∧ 0 < smoothed (weight a σ) u := by
  have H := cosWindow_tendsto (f := fun t : ℝ ↦ window t * boundary a (0,t))
    (window_cont.mul ((boundary_cont a).comp₂ continuous_const continuous_id))
  have hres : 0 < (q.totient : ℝ)⁻¹ * (Real.pi / 2) :=
    mul_pos (inv_pos.mpr (by exact_mod_cast q.totient.pos_of_neZero)) (by positivity)
  filter_upwards [H.eventually_const_lt (neg_lt_zero.mpr hres)] with u hu
  have hpos := (smoothed_limit a ha u).eventually_const_lt (u := 0) (by linarith)
  have hs : ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < σ := self_mem_nhdsWithin
  exact (hs.and hpos).exists

/-- A positive localized test supplies a prime in a fixed additive interval on
the logarithmic axis. -/
lemma eventually_prime_log_near (ha : IsUnit a) {R : ℝ}
    (hK : ∀ x : ℝ, R ≤ |x| → cosWindow window x ≤ 0) :
    ∀ᶠ u : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (p : ZMod q) = a ∧ |u - Real.log p| < R := by
  filter_upwards [eventually_smoothed_pos a ha, eventually_ge_atTop R] with u hpos hu
  obtain ⟨σ, hs, hp⟩ := hpos
  rw [smoothed_eq _ (weight_summable a hs) (weight_nonneg a σ)] at hp
  by_contra! hgap
  apply hp.not_ge
  apply tsum_nonpos
  intro n
  by_cases hn : n.Prime
  · by_cases hna : (n : ZMod q) = a
    · have h₁ := hK _ (hgap n hn hna)
      have h₂ := hK (u + Real.log n) <| calc
        R ≤ u + Real.log n := le_add_of_le_of_nonneg hu (Real.log_natCast_nonneg n)
        _ ≤ _ := le_abs_self _
      exact mul_nonpos_of_nonneg_of_nonpos (weight_nonneg a σ n) (by linarith)
    · simp [weight, hn, residueClass, hna]
  · simp [weight, hn]

/-- For each reduced residue class modulo `q`, every sufficiently large
multiplicative interval `[X,CX]` contains a prime in that class, for some `C > 1`. -/
theorem exists_prime_in_mul_interval (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    ∃ C : ℝ, 1 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∃ p : ℕ, p.Prime ∧ (p : ZMod q) = a ∧ X ≤ (p : ℝ) ∧ (p : ℝ) ≤ C * X := by
  obtain ⟨R, hR, hK⟩ := window_localizes
  refine ⟨Real.exp (2 * R), Real.one_lt_exp_iff.mpr (by positivity), ?_⟩
  have ht := tendsto_atTop_add_const_right atTop R Real.tendsto_log_atTop
  filter_upwards [ht.eventually (eventually_prime_log_near a ha hK), eventually_gt_atTop (0:ℝ)]
    with X h hX
  obtain ⟨p, hp, hpa, hnear⟩ := h
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hnear
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  refine ⟨p, hp, hpa, (Real.log_le_log_iff hX hp0).mp (by linarith), ?_⟩
  calc
    (p : ℝ) = Real.exp (Real.log p) := (Real.exp_log hp0).symm
    _ ≤ Real.exp (2 * R + Real.log X) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_add, Real.exp_log hX]

end APGap
