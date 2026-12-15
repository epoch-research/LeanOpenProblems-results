import Submission.Base

/-!
# Quantitative Landau argument for Siegel's theorem

Let `H(s) = (s-1) F(s)` where `F` has nonnegative Dirichlet coefficients and
first coefficient one. We want a lower bound on the residue `H(1)` given
`Re H(1-d) ≥ 0`. Instead of a hyperbola estimate, expand the *regular part*
`G(s) = (H(s)-H(1))/(s-1)` from `1+d` to `1-d`.

Two bounds for the negative part of the nth term suffice:
* `‖H(1)‖ / d * 2^n` by positivity of the Taylor terms of F;
* `M * (8*d)^n` by Cauchy on the circle of radius `1/4` around `1+d`.
If `8*M ≤ B^N` and `16*d*4^N ≤ 1`, a split at `4^n = B` shows that a
residue smaller than `d/(8*B)` would make these losses sum to at most `1/4`.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Siegel
open Complex Filter Topology
open scoped ComplexOrder

/-- Positive Dirichlet series, with the pole at one removed by multiplication. -/
def PositiveSeries (H : ℂ → ℂ) : Prop := ∃ a : ℕ → ℂ,
    0 ≤ a ∧ a 1 = 1 ∧ LSeries.abscissaOfAbsConv a ≤ 1 ∧
      ∀ s : ℂ, 1 < s.re → H s = (s - 1) * LSeries a s

lemma series_ge_one {a : ℕ → ℂ} (ha : 0 ≤ a) (h₁ : a 1 = 1)
    (hc : LSeries.abscissaOfAbsConv a ≤ 1) {x : ℝ} (hx : 1 < x) :
    1 ≤ (LSeries a x).re := by
  have h : Summable (LSeries.term a x) := LSeriesSummable_of_abscissaOfAbsConv_lt_re
    (hc.trans_lt (by simpa only [ofReal_re] using show (1 : EReal) < x by exact_mod_cast hx))
  have t := h.le_tsum 1 (fun n _ ↦ LSeries.term_nonneg (ha n) x)
  rw [LSeries.term_def, if_neg one_ne_zero, h₁, Nat.cast_one, one_cpow, div_one] at t
  exact (Complex.le_def.mp t).1

lemma PositiveSeries.re_pos {H : ℂ → ℂ} (h : PositiveSeries H) {x : ℝ} (hx : 1 < x) :
    0 < (H x).re := by
  obtain ⟨a,ha,ho,hc,e⟩ := h
  rw [e _ (by simpa), ← ofReal_one, ← ofReal_sub, re_ofReal_mul]
  exact mul_pos (sub_pos.mpr hx) (zero_lt_one.trans_le (series_ge_one ha ho hc hx))

/-- Reality on the real axis follows from the series by analytic continuation. -/
lemma PositiveSeries.real {H : ℂ → ℂ} (h : PositiveSeries H) (hd : Differentiable ℂ H)
    (x : ℝ) : (H x).im = 0 := by
  open scoped ComplexConjugate in
    suffices (fun z ↦ conj (H (conj z))) = H by
      simpa only [conj_ofReal, conj_eq_iff_im] using congrFun this (x : ℂ)
  obtain ⟨a,ha,_,_,e⟩ := h
  have hh : Differentiable ℂ (fun z ↦ starRingEnd ℂ (H (starRingEnd ℂ z))) :=
    fun _ ↦ differentiableAt_conj_conj_iff.mpr (hd _)
  apply AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (fun z _ ↦ hh.analyticAt z)
    (fun z _ ↦ hd.analyticAt z) (z₀ := (2 : ℂ))
  filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num :
      (1 : ℝ) < (2 : ℂ).re))] with s hs
  rw [e s hs, e _ (by rwa [conj_re]), map_mul, map_sub, map_one, starRingEnd_self_apply]
  congr 1
  rw [LSeries, LSeries, conj_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [LSeries.term_def, LSeries.term_def]
  split
  · rw [map_zero]
  · rw [map_div₀, ← conj_cpow _ _ (by rw [natCast_arg]; positivity), conj_natCast,
        conj_eq_iff_im.mpr (Complex.nonneg_iff.mp (ha n)).2.symm]

/-- The nth Taylor term at `1-d` about `1+d`. -/
private def term (d : ℝ) (n : ℕ) (G : ℂ → ℂ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * ((↑(1-d : ℝ) - ↑(1+d : ℝ)) ^ n * iteratedDeriv n G (↑(1+d : ℝ)))

private lemma term_pos {a : ℕ → ℂ} (ha : 0 ≤ a) (hc : LSeries.abscissaOfAbsConv a ≤ 1)
    {d : ℝ} (hd : 0 < d) (n : ℕ) : 0 ≤ (term d n (LSeries a)).re := by
  have hp : LSeries.abscissaOfAbsConv a < ((1+d : ℝ) : EReal) :=
    hc.trans_lt (by exact_mod_cast (lt_add_of_pos_right (1 : ℝ) hd))
  have h := (Complex.nonneg_iff.mp (LSeries.iteratedDeriv_alternating ha hp n)).1
  have he : ↑(1-d : ℝ) - (↑(1+d : ℝ) : ℂ) = ↑(2*d : ℝ) * (-1 : ℂ) := by push_cast; ring
  rw [term, he, mul_pow, mul_assoc _ ((-1 : ℂ) ^ n), ← ofReal_natCast,
    ← ofReal_inv, re_ofReal_mul, ← ofReal_pow, re_ofReal_mul]
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) h)

private lemma pole_norm (m : ℂ) {d : ℝ} (hd : 0 < d) (n : ℕ) :
    ‖term d n (fun z ↦ m * (z - 1)⁻¹)‖ = ‖m‖ / d * 2 ^ n := by
  have he : ↑(1-d : ℝ) - (↑(1+d : ℝ) : ℂ) = ↑(-(2*d) : ℝ) := by push_cast; ring
  have hc : (↑(1+d : ℝ) : ℂ) - 1 = d := by push_cast; ring
  rw [term, iteratedDeriv_const_mul_field, iteratedDeriv_comp_sub_const n Inv.inv,
    iteratedDeriv_eq_iterate]
  dsimp only
  rw [iter_deriv_inv, he, hc]
  rw [show (-1 - (n : ℤ)) = -↑(n+1 : ℕ) by omega, zpow_neg, zpow_natCast]
  simp only [norm_mul, norm_pow, norm_inv, norm_neg, norm_one, one_pow, one_mul,
    norm_natCast, norm_real, Real.norm_eq_abs, abs_of_pos hd]
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [mul_pow, pow_succ]
  field_simp
  norm_num; ring

private lemma term_lo {H : ℂ → ℂ} (h : PositiveSeries H) {d : ℝ} (hd : 0 < d) (n : ℕ) :
    (if n = 0 then 1 else 0) - ‖H 1‖ / d * 2 ^ n ≤ (term d n (dslope H 1)).re := by
  obtain ⟨a,ha,ho,hc,e⟩ := h
  have hp : LSeries.abscissaOfAbsConv a < ((1+d : ℝ) : EReal) :=
    hc.trans_lt (by exact_mod_cast (lt_add_of_pos_right (1 : ℝ) hd))
  let c : ℂ := ↑(1+d : ℝ)
  have hc' : 1 < c.re := by simp [c, hd]
  have hne : c - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ by simp [h] at hc')
  have ev : dslope H 1 =ᶠ[𝓝 c] fun s ↦ LSeries a s - H 1 * (s-1)⁻¹ := by
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hc')] with s hs
    have hs' : s ≠ 1 := fun h ↦ by change 1 < s.re at hs; simp [h] at hs
    rw [dslope_of_ne _ hs', slope_def_field, e _ hs, sub_div,
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs'), div_eq_mul_inv]
  have hD : ContDiffAt ℂ n (LSeries a) c := (LSeries_analyticOnNhd a _ hp).contDiffAt
  have hD' : ContDiffAt ℂ n (fun z : ℂ ↦ H 1 * (z - 1)⁻¹) c := by fun_prop (disch := assumption)
  have eq : term d n (dslope H 1) = term d n (LSeries a) -
      term d n (fun s ↦ H 1 * (s-1)⁻¹) := by
    unfold term
    rw [ev.iteratedDeriv_eq n, iteratedDeriv_fun_sub hD hD', mul_sub, mul_sub]
  rw [eq, sub_re, ← pole_norm _ hd]
  refine sub_le_sub ?_ (re_le_norm _)
  split
  · subst n
    simpa [term] using series_ge_one ha ho hc (lt_add_of_pos_right (1 : ℝ) hd)
  · exact term_pos ha hc hd n

private lemma term_hi {G : ℂ → ℂ} (hG : Differentiable ℂ G) {d M : ℝ} (hd : 0 < d)
    (hb : ∀ z ∈ Metric.sphere (↑(1+d : ℝ) : ℂ) (1/4), ‖G z‖ ≤ M) (n : ℕ) :
    ‖term d n G‖ ≤ M * (8*d)^n := by
  have he : ↑(1-d : ℝ) - (↑(1+d : ℝ) : ℂ) = ↑(-(2*d) : ℝ) := by push_cast; ring
  simp only [term, he, norm_mul, norm_pow, norm_inv, norm_natCast, norm_real,
    Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : 0 < 2*d)]
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by norm_num) hG.diffContOnCl hb)
    (by positivity)) (by positivity)).trans_eq ?_
  field_simp
  rw [mul_assoc M, ← mul_pow]
  ring

/-- The distance left of one that we will test. The exponent `N` can be as large as
needed for a small loss `B`, at the cost of making this (fixed) distance very small. -/
def radius (N : ℕ) : ℝ := 1 / (16 * 4^N)

lemma radius_pos (N : ℕ) : 0 < radius N := by unfold radius; positivity

lemma radius_le (N : ℕ) : radius N ≤ 1/16 := by
  have : (1 : ℝ) ≤ 4^N := one_le_pow₀ (by norm_num)
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

private lemma term_bound {H : ℂ → ℂ} (h : PositiveSeries H)
    (hG : Differentiable ℂ (dslope H 1)) {d B : ℝ} {N : ℕ} (hd : 0 < d) (hd' : d ≤ radius N)
    (hB : 1 ≤ B) (hm : ‖H 1‖ ≤ d / (8*B))
    (hb : ∀ z ∈ Metric.sphere (↑(1+d : ℝ) : ℂ) (1/4), ‖dslope H 1 z‖ ≤ B^N / 8) (n : ℕ) :
    (if n = 0 then 1 else 0) - 1/8 * (1/2)^n ≤ (term d n (dslope H 1)).re := by
  have bp : 0 < B := by linarith
  rcases le_or_gt (4^n) B with hn|hn
  · refine le_trans (sub_le_sub_left ?_ _) (term_lo h hd n)
    calc
      _ ≤ (d / (8 * 4^n)) / d * 2^n := by gcongr; exact hm.trans (by gcongr)
      _ = 1/8 * (1/2)^n := by rw [div_pow, one_pow, show (4:ℝ)^n = (2^n)^2 by rw [pow_right_comm]; norm_num]; field_simp
  · have hn' : n ≠ 0 := fun hh ↦ by rw [hh, pow_zero] at hn; exact hn.not_ge hB
    rw [if_neg hn', zero_sub]
    refine (abs_le.mp ((abs_re_le_norm _).trans ((term_hi hG hd hb n).trans ?_))).1
    calc
      _ ≤ (4^n)^N / 8 * (8*radius N)^n := by gcongr
      _ = 1/8 * (1/2)^n := by
        rw [pow_right_comm, div_mul_eq_mul_div, ← mul_pow]
        have : 4^N * (8*radius N) = (1/2 : ℝ) := by unfold radius; field_simp; ring
        rw [this]; ring

/-- Quantitative Landau lemma. The parameter `B` will be a very small power of the level. -/
theorem residue_lower {H : ℂ → ℂ} (h : PositiveSeries H) (hH : Differentiable ℂ H)
    {d B : ℝ} {N : ℕ} (hd : 0 < d) (hd' : d ≤ radius N) (hB : 1 ≤ B)
    (hb : ∀ z ∈ Metric.sphere (↑(1+d : ℝ) : ℂ) (1/4), ‖dslope H 1 z‖ ≤ B^N / 8)
    (hsign : 0 ≤ (H ↑(1-d : ℝ)).re) : d / (8 * B) ≤ ‖H 1‖ := by
  have hG : Differentiable ℂ (dslope H 1) := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hH.differentiableOn)
  by_contra! hm
  have ht : HasSum (fun n ↦ (term d n (dslope H 1)).re) (dslope H 1 ↑(1-d : ℝ)).re :=
    reCLM.hasSum (hasSum_taylorSeries_of_entire hG ↑(1+d : ℝ) ↑(1-d : ℝ))
  have hg := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)).mul_left (1/8)
  have hsum := hasSum_le (term_bound h hG hd hd' hB hm.le hb)
    ((hasSum_ite_eq 0 (1 : ℝ)).sub hg) ht
  have he : (↑(1-d : ℝ) : ℂ) - 1 = ↑(-d) := by push_cast; ring
  have hn : (↑(1-d : ℝ) : ℂ) ≠ 1 := sub_ne_zero.mp (he ▸ by exact_mod_cast (neg_ne_zero.mpr hd.ne'))
  rw [dslope_of_ne _ hn, slope_def_field, he, div_eq_inv_mul (H _ - H 1), ← ofReal_inv,
    re_ofReal_mul, sub_re, inv_neg, neg_mul, ← mul_neg, neg_sub, ← div_eq_inv_mul] at hsum
  have hlow := (le_div_iff₀ hd).mp hsum
  have hsmall := hm.trans_le (show d / (8*B) ≤ d / 8 from div_le_div_of_nonneg_left hd.le
    (by norm_num) (by linarith))
  linarith [re_le_norm (H 1)]

end E970.Siegel
