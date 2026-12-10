import FormalConjecturesUtil

/-! # Primes in invertible residue classes in power-length intervals

Only the real-axis pole at 1 of the von Mangoldt series in a residue class is needed.
Testing rescaled logarithmic prime measures against polynomials detects every open
interval in the logarithmic scale.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Filter ArithmeticFunction ArithmeticFunction.vonMangoldt Set
open scoped Topology
noncomputable section
namespace Erdos66.LogPrimesAP

variable {q : ℕ} [NeZero q] {a : ZMod q}

open Complex LSeries in
private theorem LSeries_residue_real {x : ℝ} (ha : IsUnit a) (hx : 1 < x) :
    (∑' n, residueClass a n / (n : ℝ) ^ x) =
        (LFunctionResidueClassAux a x).re + (q.totient : ℝ)⁻¹ / (x - 1) := by
  refine ofReal_injective ?_
  simp only [ofReal_tsum, ofReal_div, ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast,
    ofReal_add, ofReal_inv, ofReal_sub, ofReal_one]
  simp_rw [← LFunctionResidueClassAux_real ha hx,
    eqOn_LFunctionResidueClassAux ha <| Set.mem_ofPred.mpr (ofReal_re x ▸ hx), sub_add_cancel,
    LSeries, term]
  refine tsum_congr fun n ↦ ?_
  split_ifs with hn
  · simp only [hn, residueClass_apply_zero, ofReal_zero, zero_div]
  · rfl

private theorem tendsto_rescaled_series (ha : IsUnit a) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∑' n, residueClass a n / (n : ℝ) ^ (1 + s / T))
      atTop (𝓝 ((q.totient : ℝ)⁻¹ / s)) := by
  have hT : Tendsto (fun T : ℝ ↦ 1 + s / T) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.const_mul s)
  have hc : ContinuousOn (fun x : ℝ ↦ (LFunctionResidueClassAux a x).re) (Icc 1 2) :=
    Complex.continuous_re.continuousOn.comp (t := univ) (continuousOn_LFunctionResidueClassAux a)
      (fun _ _ ↦ trivial) |>.comp Complex.continuous_ofReal.continuousOn fun x hx ↦ by
        simpa only [Set.mem_ofPred_eq, Complex.ofReal_re] using hx.1
  have haux : Tendsto (fun T : ℝ ↦ (LFunctionResidueClassAux a (1 + s / T : ℝ)).re) atTop
      (𝓝 (LFunctionResidueClassAux a (1 : ℝ)).re) := by
    apply (hc 1 (by norm_num)).tendsto.comp
    apply tendsto_nhdsWithin_iff.mpr ⟨hT, ?_⟩
    filter_upwards [eventually_gt_atTop s] with T hT
    have hT' : 0 < T := hs.trans hT
    exact ⟨by have := div_nonneg hs.le hT'.le; linarith, by have := (div_lt_one hT').mpr hT; linarith⟩
  have h := (tendsto_inv_atTop_zero.mul haux).add_const ((q.totient : ℝ)⁻¹ / s)
  simp only [zero_mul, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [LSeries_residue_real ha (lt_add_of_pos_right 1 (div_pos hs hT))]
  simp only [add_sub_cancel_left, mul_add, add_right_inj]
  field_simp [hs.ne', hT.ne']

private def primeTerm (a : ZMod q) (x : ℝ) (n : ℕ) : ℝ :=
  (if n.Prime then residueClass a n else 0) / (n : ℝ) ^ x

omit [NeZero q] in
private theorem summable_primeTerm (a : ZMod q) {x : ℝ} (hx : 1 < x) :
    Summable (primeTerm a x) := by
  have h : Summable fun n ↦ residueClass a n / (n : ℝ) ^ x :=
    LSeries.summable_real_of_abscissaOfAbsConv_lt
      ((abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast hx))
  apply h.of_nonneg_of_le
  · intro n; unfold primeTerm; split_ifs <;> positivity [residueClass_nonneg a n]
  · intro n; unfold primeTerm; split_ifs
    · rfl
    · rw [zero_div]; positivity [residueClass_nonneg a n]

private theorem tendsto_rescaled_prime_series (ha : IsUnit a) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∑' n, primeTerm a (1 + s / T) n)
      atTop (𝓝 ((q.totient : ℝ)⁻¹ / s)) := by
  let R (T : ℝ) (n : ℕ) := (if n.Prime then 0 else residueClass a n) / (n : ℝ) ^ (1 + s / T)
  let B (n : ℕ) := (if n.Prime then 0 else residueClass a n) / (n : ℝ)
  have hB : Summable B := summable_residueClass_non_primes_div a
  have hnonneg (T : ℝ) (n : ℕ) : 0 ≤ R T n := by
    dsimp [R]; split_ifs <;> positivity [residueClass_nonneg a n]
  have hle (T : ℝ) (hT : 0 < T) (n : ℕ) : R T n ≤ B n := by
    obtain rfl | hn := n.eq_zero_or_pos
    · simp [R,B]
    dsimp [R,B]
    split_ifs with h
    · simp
    apply div_le_div_of_nonneg_left (residueClass_nonneg ..) (by exact_mod_cast hn)
    conv_lhs => rw [← Real.rpow_one n]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
    linarith [div_pos hs hT]
  have hzero : Tendsto (fun T ↦ T⁻¹ * ∑' n, R T n) atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ (show Tendsto (fun T : ℝ ↦ T⁻¹ * ∑' n, B n) atTop (𝓝 0) by
      simpa using tendsto_inv_atTop_zero.mul_const (∑' n, B n))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact mul_nonneg (by positivity) (tsum_nonneg (hnonneg T))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      gcongr _ * ?_
      exact Summable.tsum_le_tsum (hle T hT) (hB.of_nonneg_of_le (hnonneg T) (hle T hT)) hB
  have h := (tendsto_rescaled_series ha hs).sub hzero
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hsx : 1 < 1 + s / T := lt_add_of_pos_right _ (div_pos hs hT)
  have heq (n : ℕ) : primeTerm a (1 + s / T) n + R T n = residueClass a n / (n : ℝ) ^ (1 + s / T) := by
    simp [primeTerm,R,← add_div]; split_ifs <;> simp
  simp_rw [← heq, Summable.tsum_add (summable_primeTerm a hsx) (hB.of_nonneg_of_le (hnonneg T) (hle T hT))]
  ring

/-- The compact coordinate of the rescaled logarithmic prime measure. -/
private def node (T : ℝ) (n : ℕ) := (n : ℝ) ^ (-T⁻¹)

private def weight (a : ZMod q) (T : ℝ) (n : ℕ) := T⁻¹ * primeTerm a (1 + 1 / T) n

omit [NeZero q] in
private theorem moment_eq (a : ZMod q) (T : ℝ) (k n : ℕ) :
    weight a T n * node T n ^ k = T⁻¹ * primeTerm a (1 + ((k : ℝ) + 1) / T) n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [weight,primeTerm]
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [weight, primeTerm, primeTerm, node, ← Real.rpow_mul_natCast hn'.le,
    neg_mul, Real.rpow_neg hn'.le, mul_assoc]
  rw [show 1 + ((k : ℝ) + 1) / T = 1 + 1 / T + T⁻¹ * k by ring]
  rw [Real.rpow_add hn' (1 + 1 / T) (T⁻¹ * k)]
  simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

private theorem tendsto_test_polynomial (ha : IsUnit a) (P : Polynomial ℝ) :
    Tendsto (fun T : ℝ ↦ ∑' n, weight a T n * P.eval (node T n)) atTop
      (𝓝 ((q.totient : ℝ)⁻¹ * ∫ z in (0:ℝ)..1, P.eval z)) := by
  let d := Finset.range (P.natDegree + 1)
  have h1 : Tendsto (fun T : ℝ ↦ ∑ k ∈ d, P.coeff k *
      (T⁻¹ * ∑' n, primeTerm a (1 + ((k:ℝ)+1) / T) n)) atTop
      (𝓝 (∑ k ∈ d, P.coeff k * ((q.totient : ℝ)⁻¹ / ((k:ℝ) + 1)))) := by
    apply tendsto_finsetSum
    intro k hk
    exact (tendsto_rescaled_prime_series ha (show 0 < (k:ℝ)+1 by positivity)).const_mul _
  have h2 : (∑ k ∈ d, P.coeff k * ((q.totient : ℝ)⁻¹ / ((k:ℝ) + 1))) =
      (q.totient : ℝ)⁻¹ * ∫ z in (0:ℝ)..1, P.eval z := by
    simp_rw [Polynomial.eval_eq_sum_range]
    rw [intervalIntegral.integral_finsetSum (f := fun (i : ℕ) (x : ℝ) ↦ P.coeff i * x ^ i)
      (fun i _ ↦ (continuous_const.mul (continuous_id.pow i)).intervalIntegrable ..), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp; ring
  rw [← h2]
  apply h1.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hs (k : ℕ) : Summable fun n ↦ primeTerm a (1 + ((k:ℝ)+1) / T) n :=
    summable_primeTerm a (by have := div_pos (show 0 < (k:ℝ)+1 by positivity) hT; linarith)
  simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  have heq (k n : ℕ) : weight a T n * (P.coeff k * node T n ^ k) =
      P.coeff k * (T⁻¹ * primeTerm a (1 + ((k:ℝ)+1) / T) n) := by
    rw [mul_left_comm, moment_eq]
  simp_rw [heq]
  rw [Summable.tsum_finsetSum (fun i _ ↦ ((hs i).mul_left T⁻¹).mul_left (P.coeff i))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Summable.tsum_mul_left _ ((hs i).mul_left _), Summable.tsum_mul_left _ (hs i)]

private theorem polynomial_bump {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    ∃ P : Polynomial ℝ, (0 < ∫ z in (0:ℝ)..1, P.eval z) ∧
      ∀ z ∈ Icc (0:ℝ) 1, z ∉ Ioo u v → P.eval z ≤ 0 := by
  let f (z : ℝ) := max 0 (min (z-u) (v-z))
  have hc : Continuous f := continuous_const.max ((continuous_id.sub continuous_const).min
    (continuous_const.sub continuous_id))
  let I := ∫ z in (0:ℝ)..1, f z
  have hI : 0 < I := by
    apply intervalIntegral.integral_pos zero_lt_one hc.continuousOn (fun _ _ ↦ le_max_left ..)
    exact ⟨(u+v)/2, ⟨by linarith, by linarith⟩,
      lt_max_of_lt_right (lt_min (by linarith) (by linarith))⟩
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hc.continuousOn (I/4) (by positivity)
  refine ⟨p - Polynomial.C (I/4), ?_, ?_⟩
  · have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
        ((hc.sub continuous_const).intervalIntegrable 0 1) (p.continuous.intervalIntegrable 0 1)
        (g := fun x ↦ p.eval x) (f := fun x ↦ f x - I/4) fun x hx ↦ by
          linarith [(abs_lt.mp (hp x hx)).1]
    simp only [Polynomial.eval_sub, Polynomial.eval_C]
    rw [intervalIntegral.integral_sub (p.continuous.intervalIntegrable ..) intervalIntegrable_const]
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable ..) intervalIntegrable_const] at hi
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hi ⊢
    change I - I / 4 ≤ _ at hi
    linarith
  · intro z hz hz'
    have hzero : f z = 0 := by
      change max 0 (min (z-u) (v-z)) = 0
      rw [max_eq_left_iff]
      rcases le_or_gt z u with hl | hl
      · exact (min_le_left ..).trans (by linarith)
      · have hr : v ≤ z := le_of_not_gt (fun h ↦ hz' ⟨hl, h⟩)
        exact (min_le_right ..).trans (by linarith)
    have hi := (abs_lt.mp (hp z hz)).2
    simpa [hzero] using (show p.eval z - I/4 ≤ 0 by rw [hzero] at hi; linarith)

private theorem eventually_prime_log_window (ha : IsUnit a) {b c : ℝ} (hb : 0 < b) (hbc : b < c) :
    ∀ᶠ T : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (p : ZMod q) = a ∧
      Real.exp (b*T) < (p:ℝ) ∧ (p:ℝ) < Real.exp (c*T) := by
  obtain ⟨P, hP, hsign⟩ := polynomial_bump (u := Real.exp (-c)) (v := Real.exp (-b))
    (Real.exp_pos _) (Real.exp_lt_exp.mpr (neg_lt_neg hbc)) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb))
  have hpos := (tendsto_test_polynomial ha P).eventually_const_lt
    (mul_pos (inv_pos.mpr (by exact_mod_cast q.totient.pos_of_neZero)) hP)
  filter_upwards [hpos, eventually_gt_atTop (0:ℝ)] with T ht hT
  obtain ⟨p, hp⟩ : ∃ p : ℕ, 0 < weight a T p * P.eval (node T p) := by
    by_contra! he
    exact ht.not_ge (tsum_nonpos he)
  have hprime : p.Prime := by
    by_contra hn
    simp [weight,primeTerm,hn] at hp
  have hmod : (p : ZMod q) = a := by
    by_contra hm
    simp [weight, primeTerm, residueClass, hprime, hm] at hp
  have hweight : 0 ≤ weight a T p := by
    simp only [weight, primeTerm, if_pos hprime]
    positivity [residueClass_nonneg a p]
  have hppos : 0 < P.eval (node T p) := by
    by_contra! hn
    exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos hweight hn)
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hprime.pos
  have hn : node T p ∈ Icc (0:ℝ) 1 := by
    exact ⟨Real.rpow_nonneg hp'.le _, Real.rpow_le_one_of_one_le_of_nonpos
      (show 1 ≤ (p:ℝ) by exact_mod_cast hprime.pos) (neg_nonpos.mpr (inv_nonneg.mpr hT.le))⟩
  have hz : node T p ∈ Ioo (Real.exp (-c)) (Real.exp (-b)) :=
    by_contra fun h ↦ hppos.not_ge (hsign _ hn h)
  rw [node, Real.rpow_def_of_pos hp'] at hz
  have hz₁ := Real.exp_lt_exp.mp hz.1
  have hz₂ := Real.exp_lt_exp.mp hz.2
  have h₁ : b < Real.log (p:ℝ) / T := by rw [div_eq_mul_inv]; linarith only [hz₂]
  have h₂ : Real.log (p:ℝ) / T < c := by rw [div_eq_mul_inv]; linarith only [hz₁]
  refine ⟨p, hprime, hmod, ?_, ?_⟩
  · simpa only [Real.exp_log hp'] using Real.exp_lt_exp.mpr ((lt_div_iff₀ hT).mp h₁)
  · simpa only [Real.exp_log hp'] using Real.exp_lt_exp.mpr ((div_lt_iff₀ hT).mp h₂)

/-- Every power-length interval eventually contains a prime in a prescribed invertible
residue class. No uniformity in the modulus or in the exponent is asserted. -/
theorem eventually_exists_prime_in_power_window (ha : IsUnit a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (p : ZMod q) = a ∧ X < (p:ℝ) ∧ (p:ℝ) < X ^ (1+ε) := by
  have h := Real.tendsto_log_atTop.eventually
    (eventually_prime_log_window (a := a) ha zero_lt_one (lt_add_of_pos_right 1 hε))
  filter_upwards [h, eventually_gt_atTop (0:ℝ)] with X hx hX
  obtain ⟨p, hprime, hmod, h₁, h₂⟩ := hx
  exact ⟨p,hprime,hmod, by simpa [Real.exp_log hX] using h₁,
      by simpa [Real.rpow_def_of_pos hX, mul_comm] using h₂⟩

end Erdos66.LogPrimesAP
