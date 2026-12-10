import Submission.Proof.Profile4.QuadCore

/-!
# Regularity of the logarithmic quadrature tests

In the reciprocal coordinate `s = v⁻¹ - 1` we have `v⁻¹ ≤ exp s`. Thus the
profile estimates at exponent five pay for both the singular denominators
and the derivative of the change of variables. The derivative witness in
`Regular` is set to zero at the origin and at the possible profile corner.
-/

set_option autoImplicit false
noncomputable section
namespace Profile4
open Real Set Filter MeasureTheory
open scoped Topology

/-- Estimates on the punctured half interval, allowing one corner `e`. No
condition is imposed on `f 0` until we pass to `Regular`. -/
private structure TestBounds (d : ℕ) (K e : ℝ) (f : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ K
  value : ∀ v : ℝ, 0 < v → v ≤ 1/2 → |f v| ≤ K * v^(d+1)
  cont : ∀ v : ℝ, 0 < v → v ≤ 1/2 → ContinuousAt f v
  slope : ∀ v : ℝ, 0 < v → v ≤ 1/2 → v ≠ e →
    ∃ D, HasDerivAt f D v ∧ |D| ≤ K * v^d

private theorem TestBounds.regular {d : ℕ} {K e r : ℝ} {f : ℝ → ℝ}
    (h : TestBounds d K e f) (h0 : f 0 = 0) (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    Regular d K r f := by
  classical
  have hval (v : ℝ) (hv : v ∈ Icc 0 r) : |f v| ≤ K * v^(d+1) := by
    rcases hv.1.eq_or_lt with hzero | hpos
    · simp [← hzero, h0]
    · exact h.value v hpos (hv.2.trans hr')
  have hc : ContinuousOn f (Icc 0 r) := by
    intro v hv
    rcases hv.1.eq_or_lt with rfl | hpos
    · change Tendsto f (𝓝[Icc 0 r] 0) (𝓝 (f 0))
      rw [h0, tendsto_zero_iff_abs_tendsto_zero]
      refine squeeze_zero' (g := fun v : ℝ ↦ K * v^(d+1))
        (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht using hval t ht
      · have hp : Continuous (fun v : ℝ ↦ K * v^(d+1)) := by fun_prop
        simpa using hp.continuousWithinAt.tendsto (x := 0) (s := Icc 0 r)
    · exact (h.cont v hpos (hv.2.trans hr')).continuousWithinAt
  let A : Set ℝ := Ioi 0 \ {e}
  have hA : MeasurableSet A := measurableSet_Ioi.diff (measurableSet_singleton e)
  let F' := A.indicator (deriv f)
  have hgood {v : ℝ} (hv : v ∈ A) (hvr : v ≤ r) :
      HasDerivAt f (F' v) v ∧ |F' v| ≤ K * v^d := by
    obtain ⟨D, hD, hDb⟩ := h.slope v hv.1 (hvr.trans hr') hv.2
    rw [show F' v = D from (indicator_of_mem hv _).trans hD.deriv]
    exact ⟨hD, hDb⟩
  have hbound (v : ℝ) (hv : v ∈ Icc 0 r) : |F' v| ≤ K * v^d := by
    by_cases ha : v ∈ A
    · exact (hgood ha hv.2).2
    · rw [show F' v = 0 from indicator_of_notMem ha _, abs_zero]
      exact mul_nonneg h.nonneg (pow_nonneg hv.1 _)
  have hint : IntervalIntegrable F' volume 0 r := by
    have hp : Continuous (fun v : ℝ ↦ K * v^d) := by fun_prop
    apply (hp.intervalIntegrable ..).mono_fun' ((measurable_deriv f).indicator hA).aestronglyMeasurable
    rw [uIoc_of_le hr]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact hbound v (Ioc_subset_Icc_self hv)
  refine ⟨hval r ⟨hr, le_rfl⟩, F', hint, ?_, hbound⟩
  apply tail_integral_of_hasDerivAt_off_finset {e} hc hint
  intro v hv he
  exact (hgood ⟨hv.1, by simpa only [Finset.mem_singleton, Set.mem_singleton_iff] using he⟩ hv.2.le).1

/-- Dividing a test by the coordinate costs one order of vanishing, both
for the value and (by the quotient rule) for the slope. -/
private theorem TestBounds.div_coord {d : ℕ} {K e : ℝ} {f : ℝ → ℝ}
    (h : TestBounds (d+1) K e f) : TestBounds d (2*K) e (fun v ↦ f v / v) := by
  refine ⟨by linarith [h.nonneg], ?_, ?_, ?_⟩
  · intro v hv hv'
    rw [abs_div, abs_of_pos hv, div_le_iff₀ hv]
    calc
      |f v| ≤ K * v^(d+1+1) := h.value v hv hv'
      _ ≤ (2*K) * v^(d+1) * v := by
        rw [pow_succ v (d+1), ← mul_assoc]
        gcongr
        linarith [h.nonneg]
  · intro v hv hv'
    exact (h.cont v hv hv').div continuousAt_id hv.ne'
  · intro v hv hv' he
    obtain ⟨D, hD, hDb⟩ := h.slope v hv hv' he
    refine ⟨(D*v - f v) / v^2, by simpa [Pi.div_def, id] using hD.div (hasDerivAt_id v) hv.ne', ?_⟩
    rw [abs_div, abs_of_pos (sq_pos_of_pos hv), div_le_iff₀ (sq_pos_of_pos hv)]
    calc
      |D*v - f v| ≤ |D*v| + |f v| := abs_sub ..
      _ ≤ (K*v^(d+1))*v + K*v^(d+1+1) := by
        rw [abs_mul, abs_of_pos hv]
        exact add_le_add (mul_le_mul_of_nonneg_right hDb hv.le) (h.value v hv hv')
      _ = 2*K*v^d*v^2 := by ring

/-- Decay at exponent `n` absorbs `n` inverse powers of the coordinate. -/
private lemma exp_neg_recip_le_pow (n : ℕ) {v : ℝ} (hv : 0 < v) :
    exp (-(n : ℝ) * (v⁻¹-1)) ≤ v^n := by
  have hx : v⁻¹ ≤ exp (v⁻¹-1) := by linarith [Real.add_one_le_exp (v⁻¹-1)]
  have hi : (exp (v⁻¹-1))⁻¹ ≤ v := by simpa using inv_anti₀ (inv_pos.mpr hv) hx
  rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, ← inv_pow]
  exact pow_le_pow_left₀ (inv_nonneg.mpr (exp_pos _).le) hi n

/-- Compose a rapidly decaying profile with `v ↦ v⁻¹-1`. Its derivative
loses two powers; one corner at `k` becomes a corner at `(k+1)⁻¹`. -/
private lemma bounds_recip {h : ℝ → ℝ} {C D k : ℝ} (d : ℕ) (hd : d ≤ 3)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hc : Continuous h)
    (hval : ∀ x : ℝ, 1 ≤ x → |h x| ≤ C * exp (-5*x))
    (hder : ∀ x : ℝ, 1 ≤ x → x ≠ k → ∃ a, HasDerivAt h a x ∧ |a| ≤ D * exp (-5*x)) :
    TestBounds d (C+D) (k+1)⁻¹ (fun v ↦ h (v⁻¹-1)) := by
  have harg {v : ℝ} (hv : 0 < v) (hvb : v ≤ 1/2) : 1 ≤ v⁻¹-1 := by
    have hi := inv_anti₀ hv hvb
    norm_num at hi
    linarith
  refine ⟨add_nonneg hC hD, ?_, ?_, ?_⟩
  · intro v hv hvb
    calc
      |h (v⁻¹-1)| ≤ C * exp (-5*(v⁻¹-1)) := hval _ (harg hv hvb)
      _ ≤ C * v^5 := mul_le_mul_of_nonneg_left (exp_neg_recip_le_pow 5 hv) hC
      _ ≤ (C+D) * v^(d+1) := mul_le_mul (by linarith)
        (pow_le_pow_of_le_one hv.le (by linarith) (by omega)) (pow_nonneg hv.le _) (add_nonneg hC hD)
  · intro v hv _
    exact hc.continuousAt.comp ((continuousAt_inv₀ hv.ne').sub continuousAt_const)
  · intro v hv hvb hne
    have hnk : v⁻¹-1 ≠ k := by
      intro heq
      exact hne (by simpa using congrArg Inv.inv (show v⁻¹ = k+1 by linarith))
    obtain ⟨a, ha, ha'⟩ := hder _ (harg hv hvb) hnk
    refine ⟨_, ha.comp v ((hasDerivAt_inv hv.ne').sub_const 1), ?_⟩
    rw [abs_mul, abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos hv), ← div_eq_mul_inv,
      div_le_iff₀ (sq_pos_of_pos hv)]
    calc
      |a| ≤ D * exp (-5*(v⁻¹-1)) := ha'
      _ ≤ D * v^5 := mul_le_mul_of_nonneg_left (exp_neg_recip_le_pow 5 hv) hD
      _ = D * v^3 * v^2 := by ring
      _ ≤ (C+D) * v^d * v^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact mul_le_mul (by linarith) (pow_le_pow_of_le_one hv.le (by linarith) hd)
          (pow_nonneg hv.le _) (add_nonneg hC hD)

/-- Uniform value and slope bounds for the weight `(1-v)⁻ʲ` on `v ≤ 1/2`. -/
private lemma weight_estimates {j : ℕ} (hj : j ≤ 3) {v : ℝ} (hv : v ≤ 1/2) :
    |((1-v)⁻¹)^j| ≤ 8 ∧
    ∃ w, HasDerivAt (fun t : ℝ ↦ ((1-t)⁻¹)^j) w v ∧ |w| ≤ 96 := by
  have hv' : 0 < 1-v := by linarith
  have hu : (1-v)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hv').2 (by linarith)
  have hu0 := (inv_pos.mpr hv').le
  have hpow (i : ℕ) (hi : i ≤ 3) : ((1-v)⁻¹)^i ≤ 8 := calc
    _ ≤ (2:ℝ)^i := pow_le_pow_left₀ hu0 hu _
    _ ≤ (2:ℝ)^3 := pow_le_pow_right₀ (by norm_num) hi
    _ = 8 := by norm_num
  have hu' : HasDerivAt (fun t : ℝ ↦ (1-t)⁻¹) (((1-v)⁻¹)^2) v := by
    simpa [inv_pow] using ((hasDerivAt_id v).const_sub 1).fun_inv hv'.ne'
  refine ⟨by simpa only [abs_of_nonneg (pow_nonneg hu0 _)] using hpow j hj, _, hu'.fun_pow j, ?_⟩
  change |(j:ℝ) * ((1-v)⁻¹)^(j-1) * ((1-v)⁻¹)^2| ≤ 96
  rw [abs_of_nonneg (by positivity)]
  calc _ ≤ (3:ℝ) * 8 * 2^2 := by
           gcongr
           · exact_mod_cast hj
           · exact hpow _ (by omega)
       _ = _ := by norm_num

private lemma TestBounds.weight {d : ℕ} {K e : ℝ} {f : ℝ → ℝ}
    (h : TestBounds d K e f) {j : ℕ} (hj : j ≤ 3) :
    TestBounds d (104*K) e (fun v ↦ ((1-v)⁻¹)^j * f v) := by
  refine ⟨by linarith [h.nonneg], ?_, ?_, ?_⟩
  · intro v hv hvb
    rw [abs_mul]
    calc
      _ ≤ 8 * (K * v^(d+1)) := mul_le_mul (weight_estimates hj hvb).1
        (h.value v hv hvb) (abs_nonneg _) (by norm_num)
      _ ≤ 104*K * v^(d+1) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith [h.nonneg]) (pow_nonneg hv.le _)
  · intro v hv hvb
    obtain ⟨_, hw, _⟩ := (weight_estimates hj hvb).2
    exact hw.continuousAt.mul (h.cont v hv hvb)
  · intro v hv hvb he
    obtain ⟨hwval, w, hw, hw'⟩ := weight_estimates hj hvb
    obtain ⟨D, hD, hD'⟩ := h.slope v hv hvb he
    have hfv : |f v| ≤ K * v^d := (h.value v hv hvb).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hv.le (by linarith) (by omega)) h.nonneg)
    refine ⟨_, hw.fun_mul hD, ?_⟩
    calc |w*f v + ((1-v)⁻¹)^j*D| ≤ |w*f v| + |((1-v)⁻¹)^j*D| := abs_add_le ..
         _ ≤ 96*(K*v^d) + 8*(K*v^d) := by
           simp only [abs_mul]
           exact add_le_add (mul_le_mul hw' hfv (abs_nonneg _) (by norm_num))
             (mul_le_mul hwval hD' (abs_nonneg _) (by norm_num))
         _ = _ := by ring

/-- The rescaled tests for the signed derivative profiles have order two
at zero, uniformly in the component, degree and endpoint. -/
theorem regular_qtest_Hc : ∃ K ≥ (0:ℝ), ∀ j : ℕ, j ≤ 3 → ∀ b (r : ℝ),
    0 ≤ r → r ≤ 1/2 → Regular 1 K r (qtest j (Hc b)) := by
  obtain ⟨C, hC, hval⟩ := Hc_decay 5
  obtain ⟨D, hD, hder⟩ := deriv_Hc_decay 5
  refine ⟨104 * (2*(C+D)), by positivity, ?_⟩
  intro j hj b r hr hr'
  have h : TestBounds 2 (C+D) (cut b+1)⁻¹ (fun v ↦ Hc b (v⁻¹-1)) := by
    apply bounds_recip 2 (by decide) hC hD (cont_Hc b) (hval b)
    intro x _ hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · exact ⟨0, hasDerivAt_Hc_of_lt_cut b hlt, by simpa using mul_nonneg hD (exp_pos _).le⟩
    · exact ⟨_, (hasDerivAt_Hc b hgt).differentiableAt.hasDerivAt, hder b x hgt⟩
  change Regular 1 _ r (fun v ↦ ((1-v)^j)⁻¹ * Hc b (v⁻¹-1) / v)
  simpa only [inv_pow, mul_div_assoc] using
    (h.div_coord.weight hj).regular (by simp) hr hr'

private lemma hasDerivAt_G_of_lt_lo (b : Bool) {x : ℝ} (hx : x < lo b) :
    HasDerivAt (G b) 0 x := by
  apply (hasDerivAt_const x (G b (lo b))).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hx] with t ht
  simpa [max_eq_right ht.le] using (G_at_max_lo b t).symm

/-- The constant continuation of `G` below `lo b` allows the full half interval. -/
theorem regular_gtest_half : ∃ K ≥ (0:ℝ), ∀ b (r : ℝ),
    0 ≤ r → r ≤ 1/2 → Regular 1 K r (gtest b) := by
  obtain ⟨C, hC, hval⟩ := G_decay 5
  obtain ⟨D, hD, hder⟩ := deriv_G_decay 5
  refine ⟨2*(2*(C+D)), by positivity, ?_⟩
  intro b r hr hr'
  have h : TestBounds 3 (C+D) (lo b+1)⁻¹ (fun v ↦ G b (v⁻¹-1) - 1) := by
    apply bounds_recip 3 le_rfl hC hD ((cont_G b).sub continuous_const) (hval b)
    intro x _ hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · exact ⟨0, (hasDerivAt_G_of_lt_lo b hlt).sub_const 1,
        by simpa using mul_nonneg hD (exp_pos _).le⟩
    · exact ⟨_, (hasDerivAt_G b hgt).differentiableAt.hasDerivAt.sub_const 1, hder b x hgt⟩
  change Regular 1 _ r (fun v ↦ (G b (v⁻¹-1)-1) / v^2)
  simpa only [div_div, sq] using h.div_coord.div_coord.regular (by simp) hr hr'

/-- Regularity up to the endpoint corresponding to the natural domain of `G b`. -/
theorem regular_gtest : ∃ K ≥ (0:ℝ), ∀ b (r : ℝ),
    0 ≤ r → r ≤ (lo b+1)⁻¹ → Regular 1 K r (gtest b) := by
  obtain ⟨K, hK, h⟩ := regular_gtest_half
  exact ⟨K, hK, fun b r hr hr' ↦ h b r hr (hr'.trans (by cases b <;> norm_num))⟩

private lemma qtest_bar_eq (j : ℕ) : qtest j bar = fun v ↦ ((1-v)⁻¹)^j * v := by
  funext v
  have ht : 1 + (v⁻¹-1) = v⁻¹ := by ring
  have hdiv : v^2 / v = v := by
    rcases eq_or_ne v 0 with rfl | hv
    · norm_num
    · rw [sq, mul_div_cancel_right₀ _ hv]
  simp only [qtest, bar, ht, inv_pow, inv_inv, mul_div_assoc, hdiv]

/-- The barrier becomes `v * (1-v)⁻ʲ`, of order one rather than two. -/
theorem regular_bar : ∃ K ≥ (0:ℝ), ∀ j : ℕ, j ≤ 3 → ∀ r : ℝ,
    0 ≤ r → r ≤ 1/2 → Regular 0 K r (qtest j bar) := by
  have h : TestBounds 0 1 0 id := by
    refine ⟨by norm_num, ?_, fun _ _ _ ↦ continuousAt_id, ?_⟩
    · intro v hv _
      simp [abs_of_pos hv]
    · intro v _ _ _
      exact ⟨1, hasDerivAt_id v, by simp⟩
  refine ⟨104, by norm_num, ?_⟩
  intro j hj r hr hr'
  rw [qtest_bar_eq]
  simpa using (h.weight hj).regular (by simp) hr hr'

end Profile4
