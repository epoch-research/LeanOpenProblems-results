import Submission.Proof.Profile4.QuadCore

/-!
# Exact continuum quadratures

In the reciprocal coordinate the delay equations give primitives for both
profile tests. We use FTC with one-sided limits, so no value of `Hc b 0`
is mistaken for the limit of `Hc b v⁻¹` as `v` decreases to zero.
-/

set_option autoImplicit false
noncomputable section
namespace Profile4
open Real Set Filter MeasureTheory
open scoped Topology

/-- Exponential decay absorbs the shift and any fixed power of `1/v`. -/
private lemma tendsto_recip_shift_div_pow {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ x : ℝ, 1 ≤ x → |f x| ≤ C * exp (-x)) (a : ℝ) (k : ℕ) :
    Tendsto (fun v : ℝ ↦ f (v⁻¹ - a) / v^k) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ ↦ f (x-a) * x^k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (g := fun x : ℝ ↦ (C * exp a) * (x^k * exp (-x)))
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (a+1), eventually_ge_atTop (0 : ℝ)] with x hx hx₀
      change |f (x-a) * x^k| ≤ _
      rw [abs_mul, abs_of_nonneg (pow_nonneg hx₀ k)]
      calc
        _ ≤ (C * exp (-(x-a))) * x^k :=
          mul_le_mul_of_nonneg_right (hf _ (by linarith)) (pow_nonneg hx₀ k)
        _ = _ := by rw [show -(x-a) = a + -x by ring, exp_add]; ring
    · simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul (C * exp a)
  simpa only [Function.comp_def, div_eq_mul_inv, inv_pow] using ht.comp tendsto_inv_nhdsGT_zero

private lemma continuousOn_of_right_limit {f : ℝ → ℝ} {r : ℝ}
    (h₀ : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) (h : ∀ v ∈ Ioc 0 r, ContinuousAt f v) :
    ContinuousOn f (Icc 0 r) := by
  intro v hv
  rcases hv.1.eq_or_lt with rfl | hv₀
  · exact (continuousWithinAt_Ioi_iff_Ici.mp h₀).mono Icc_subset_Ici_self
  · exact (h v ⟨hv₀, hv.2⟩).continuousWithinAt

private lemma continuousAt_recip_weight (j : ℕ) {v : ℝ} (hv : v < 1) :
    ContinuousAt (fun t : ℝ ↦ ((1-t)^j)⁻¹) v :=
  ((continuousAt_const.sub continuousAt_id).pow j).inv₀ (pow_ne_zero j (sub_pos.mpr hv).ne')

/-- With the zero convention in `qtest`, the profile test is right continuous
at zero and continuous up to any endpoint short of its pole at one. -/
theorem continuousOn_qtest_Hc (j : ℕ) (b : Bool) {r : ℝ} (hr : r < 1) :
    ContinuousOn (qtest j (Hc b)) (Icc 0 r) := by
  apply continuousOn_of_right_limit
  · obtain ⟨C, _, hC⟩ := Hc_decay 1
    have ht := tendsto_recip_shift_div_pow (f := Hc b) (C := C) (by simpa using hC b) 1 1
    have hw := (continuousAt_recip_weight j zero_lt_one).continuousWithinAt (s := Ioi 0)
    unfold qtest
    simpa [mul_div_assoc] using hw.tendsto.mul ht
  · intro v hv
    exact ((continuousAt_recip_weight j (hv.2.trans_lt hr)).mul ((cont_Hc b).continuousAt.comp
      ((continuousAt_inv₀ hv.1.ne').sub continuousAt_const))).div continuousAt_id hv.1.ne'

/-- The two inverse powers in `gtest` still leave a vanishing test at zero. -/
theorem continuousOn_gtest (b : Bool) (r : ℝ) : ContinuousOn (gtest b) (Icc 0 r) := by
  apply continuousOn_of_right_limit
  · obtain ⟨C, _, hC⟩ := G_decay 1
    unfold gtest
    simpa using tendsto_recip_shift_div_pow (f := fun x ↦ G b x - 1) (C := C)
      (by simpa using hC b) 1 2
  · intro v hv
    exact (((cont_G b).continuousAt.comp ((continuousAt_inv₀ hv.1.ne').sub continuousAt_const)).sub
      continuousAt_const).div (continuousAt_id.pow 2) (pow_ne_zero _ hv.1.ne')

/-- The ideal degree-two transfer of the opposite profile is exact, including
when the upper endpoint is the reciprocal cut. -/
theorem iq_qtest_eq_Hc (b : Bool) {r : ℝ} (hr : 0 < r) (hcap : r ≤ (cut b)⁻¹) :
    iq r (qtest 2 (Hc (!b))) = Hc b r⁻¹ := by
  have hr₁ : r < 1 := hcap.trans_lt (by cases b <;> norm_num)
  have hd (v : ℝ) (hv : v ∈ Ioo 0 r) :
      HasDerivAt (fun t : ℝ ↦ Hc b t⁻¹) (qtest 2 (Hc (!b)) v) v := by
    have hcut : cut b < v⁻¹ := by simpa using inv_strictAnti₀ hv.1 (hv.2.trans_le hcap)
    apply ((hasDerivAt_Hc b hcut).comp v (hasDerivAt_inv hv.1.ne')).congr_deriv
    have h₁ : 1-v ≠ 0 := (sub_pos.mpr (hv.2.trans hr₁)).ne'
    have hshift : v⁻¹ - 1 = (1-v)/v := by rw [sub_div, one_div, div_self hv.1.ne']
    unfold qtest
    rw [hshift]
    field_simp [hv.1.ne', h₁]
  have hright : ContinuousAt (fun t : ℝ ↦ Hc b t⁻¹) r :=
    (cont_Hc b).continuousAt.comp (continuousAt_inv₀ hr.ne')
  simpa only [iq, sub_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr hd
    ((continuousOn_qtest_Hc 2 (!b) hr₁).intervalIntegrable_of_Icc hr.le)
    ((tendsto_Hc b).comp tendsto_inv_nhdsGT_zero) hright.continuousWithinAt.tendsto

/-- The primitive of the signed main test is `1/v - (1/v) G b (1/v)`.
The mass-delay equation holds on the open interval even at the maximal cap. -/
theorem iq_gtest (b : Bool) {r : ℝ} (hr : 0 < r) (hcap : r ≤ (cut b)⁻¹) :
    iq r (gtest (!b)) = -r⁻¹ * (G b r⁻¹ - 1) := by
  let F := fun t : ℝ ↦ t⁻¹ - t⁻¹ * G b t⁻¹
  have hd (v : ℝ) (hv : v ∈ Ioo 0 r) : HasDerivAt F (gtest (!b) v) v := by
    have hcut : cut b < v⁻¹ := by simpa using inv_strictAnti₀ hv.1 (hv.2.trans_le hcap)
    have h₂ : (2 : ℝ) ≤ cut b := by cases b <;> norm_num
    apply (((hasDerivAt_id v⁻¹).sub (hasDerivAt_mass_G b (h₂.trans_lt hcut))).comp v
      (hasDerivAt_inv hv.1.ne')).congr_deriv
    unfold gtest
    ring
  have hzero : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨C, _, hC⟩ := G_decay 1
    have ht := tendsto_recip_shift_div_pow (f := fun x ↦ G b x - 1) (C := C)
      (by simpa using hC b) 0 1
    simp only [sub_zero, pow_one] at ht
    apply (show Tendsto (fun t : ℝ ↦ -((G b t⁻¹ - 1) / t)) (𝓝[>] 0) (𝓝 0) by
      simpa using ht.neg).congr
    intro t; dsimp [F]; ring
  have hright : ContinuousAt F r := by
    have hi := continuousAt_inv₀ hr.ne'
    exact hi.sub (hi.mul ((cont_G b).continuousAt.comp hi))
  calc
    _ = F r - 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr hd
      ((continuousOn_gtest (!b) r).intervalIntegrable_of_Icc hr.le) hzero hright.continuousWithinAt.tendsto
    _ = _ := by dsimp [F]; ring

/- The elementary barrier. -/

/-- Cancellation is valid even at `v = 0`: `v * v / v = v` with Lean's
zero-division convention. No endpoint term is discarded. -/
theorem qtest_bar_apply (j : ℕ) (v : ℝ) : qtest j bar v = v / (1-v)^j := by
  have hbar : bar (v⁻¹-1) = v^2 := by
    rw [bar, show 1 + (v⁻¹-1) = v⁻¹ by ring, inv_pow, inv_inv]
  rw [qtest, hbar, mul_div_assoc, sq v, mul_self_div_self, div_eq_inv_mul]

theorem iq_qtest_bar (j : ℕ) (r : ℝ) :
    iq r (qtest j bar) = ∫ v in (0 : ℝ)..r, v / (1-v)^j := by
  simp only [iq, qtest_bar_apply]

private lemma intervalIntegrable_bar_kernel (j : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    IntervalIntegrable (fun v : ℝ ↦ v / (1-v)^j) volume 0 r := by
  apply ContinuousOn.intervalIntegrable_of_Icc hr
  exact continuousOn_id.div ((continuousOn_const.sub continuousOn_id).pow j)
    (fun v hv ↦ pow_ne_zero _ (sub_pos.mpr (hv.2.trans_lt hr₁)).ne')

private lemma iq_bar_of_primitive {j : ℕ} {F : ℝ → ℝ} (h₀ : F 0 = 0)
    (hd : ∀ v : ℝ, v < 1 → HasDerivAt F (v / (1-v)^j) v) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    iq r (qtest j bar) = F r := by
  rw [iq_qtest_bar]
  calc
    _ = F r - F 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v hv ↦
      hd v (((uIcc_of_le hr) ▸ hv).2.trans_lt hr₁)) (intervalIntegrable_bar_kernel j hr hr₁)
    _ = F r := by rw [h₀, sub_zero]

private lemma hasDerivAt_ratio {v : ℝ} (hv : v < 1) :
    HasDerivAt (fun t : ℝ ↦ t / (1-t)) ((1-v)^2)⁻¹ v := by
  apply ((hasDerivAt_id v).fun_div ((hasDerivAt_id v).const_sub 1) (sub_pos.mpr hv).ne').congr_deriv
  dsimp; ring

/-- The degree-two barrier integral includes the logarithmic term. -/
theorem iq_qtest_bar_two {r : ℝ} (hr : 0 ≤ r) (hcap : r ≤ 1/2) :
    iq r (qtest 2 bar) = r / (1-r) + log (1-r) := by
  apply iq_bar_of_primitive (F := fun v ↦ v / (1-v) + log (1-v)) (by simp) _ hr (by linarith)
  intro v hv
  have h₁ : 1-v ≠ 0 := (sub_pos.mpr hv).ne'
  have hu : HasDerivAt (fun t : ℝ ↦ 1-t) (-1) v := (hasDerivAt_id v).const_sub 1
  apply ((hasDerivAt_ratio hv).add (hu.log h₁)).congr_deriv
  field_simp [h₁]; ring

/-- At degree three the primitive is half the square of `v / (1-v)`. -/
theorem iq_qtest_bar_three {r : ℝ} (hr : 0 ≤ r) (hcap : r ≤ 1/2) :
    iq r (qtest 3 bar) = r^2 / (2 * (1-r)^2) := by
  calc
    _ = (r / (1-r))^2 / 2 := by
      apply iq_bar_of_primitive (F := fun v ↦ (v / (1-v))^2 / 2) (by norm_num) _ hr (by linarith)
      intro v hv
      apply (((hasDerivAt_ratio hv).fun_pow 2).div_const 2).congr_deriv
      dsimp; field_simp [(sub_pos.mpr hv).ne']
    _ = _ := by rw [div_pow, div_div, mul_comm _ (2 : ℝ)]

/-- On the half interval every barrier of degree at most three is dominated
pointwise by the degree-three barrier. -/
theorem iq_qtest_bar_le {j : ℕ} (hj : j ≤ 3) {r : ℝ} (hr : 0 ≤ r) (hcap : r ≤ 1/2) :
    iq r (qtest j bar) ≤ r^2 / (2 * (1-r)^2) := by
  have hr₁ : r < 1 := by linarith
  rw [← iq_qtest_bar_three hr hcap, iq_qtest_bar, iq_qtest_bar]
  apply intervalIntegral.integral_mono_on hr (intervalIntegrable_bar_kernel j hr hr₁)
    (intervalIntegrable_bar_kernel 3 hr hr₁)
  intro v hv
  have hpos : 0 < 1-v := sub_pos.mpr (hv.2.trans_lt hr₁)
  exact div_le_div_of_nonneg_left hv.1 (pow_pos hpos _) (pow_le_pow_of_le_one hpos.le
    (sub_le_self _ hv.1) hj)

theorem iq_qtest_bar_two_le {r : ℝ} (hr : 0 ≤ r) (hcap : r ≤ 1/2) :
    iq r (qtest 2 bar) ≤ r^2 / (2 * (1-r)^2) :=
  iq_qtest_bar_le (by decide) hr hcap

end Profile4
