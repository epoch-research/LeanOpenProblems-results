import FormalConjecturesUtil

/-!
# A logarithmic prime-interval estimate for a fixed progression

On the real axis the L-series for the von Mangoldt function in an invertible
progression has a simple pole at one. Three Laplace moments suffice to show
that, for large `X`, the interval `(X,X^8)` contains a prime of that progression.
-/

set_option linter.unusedSectionVars false

namespace Erdos66.PrimeInterval

open Filter Topology ArithmeticFunction vonMangoldt LSeries Complex

variable {q : ℕ} [NeZero q]

private noncomputable def weight (a : ZMod q) (n : ℕ) : ℝ :=
  (if n.Prime then residueClass a n else 0) / n

private noncomputable def termP (a : ZMod q) (u : ℝ) (n : ℕ) : ℝ :=
  weight a n * (n : ℝ) ^ (-u)

private lemma termP_eq (a : ZMod q) (u : ℝ) (n : ℕ) :
    termP a u n = if n.Prime then residueClass a n / (n : ℝ) ^ (1 + u) else 0 := by
  by_cases hn : n.Prime
  · have hpos : 0 < (n : ℝ) := by exact_mod_cast hn.pos
    simp only [termP, weight, hn, if_true, Real.rpow_neg hpos.le, Real.rpow_add hpos, Real.rpow_one]
    ring
  · simp [termP, weight, hn]

private lemma summable_all (a : ZMod q) {u : ℝ} (hu : 0 < u) :
    Summable (fun n : ℕ ↦ residueClass a n / (n : ℝ) ^ (1 + u)) :=
  summable_real_of_abscissaOfAbsConv_lt <|
    (abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast (show (1 : ℝ) < 1 + u by linarith))

private lemma summable_P (a : ZMod q) {u : ℝ} (hu : 0 < u) : Summable (termP a u) := by
  refine ((summable_all a hu).indicator {n | n.Prime}).congr fun n ↦ ?_
  simp [termP_eq, Set.indicator_apply]

private lemma sum_all_eq (a : ZMod q) (ha : IsUnit a) {x : ℝ} (hx : 1 < x) :
    ∑' n, residueClass a n / (n : ℝ) ^ x =
      (LFunctionResidueClassAux a x).re + (q.totient : ℝ)⁻¹ / (x-1) := by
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

private lemma lim_all (a : ZMod q) (ha : IsUnit a) :
    Tendsto (fun u : ℝ ↦ u * (∑' n, residueClass a n / (n : ℝ) ^ (1+u)))
      (𝓝[>] 0) (𝓝 (q.totient : ℝ)⁻¹) := by
  have hu : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hsc : Tendsto (fun u : ℝ ↦ ((1 + u : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[{s : ℂ | 1 ≤ s.re}] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [Function.comp_def] using continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.add hu : Tendsto (fun u : ℝ ↦ 1+u) _ _)
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      simpa using (show (1:ℝ) ≤ 1 + u by linarith)
  have hA := continuous_re.continuousAt.tendsto.comp <|
    ((continuousOn_LFunctionResidueClassAux a).continuousWithinAt (by simp : (1:ℂ) ∈ {s | 1 ≤ s.re})).tendsto.comp hsc
  have h := (hu.mul hA).add (tendsto_const_nhds (x := (q.totient : ℝ)⁻¹))
  simp only [zero_mul, zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  rw [sum_all_eq a ha (by linarith), add_sub_cancel_left]
  dsimp only [Function.comp_apply]
  field_simp

private noncomputable def termN (a : ZMod q) (u : ℝ) (n : ℕ) : ℝ :=
  (if n.Prime then 0 else residueClass a n) / (n : ℝ) ^ (1+u)

private lemma termN_nonneg (a : ZMod q) (u : ℝ) (n : ℕ) : 0 ≤ termN a u n := by
  unfold termN
  split_ifs <;> positivity [residueClass_nonneg a n]

private lemma termN_le (a : ZMod q) {u : ℝ} (hu : 0 < u) (n : ℕ) :
    termN a u n ≤ (if n.Prime then 0 else residueClass a n) / n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [termN]
  apply div_le_div_of_nonneg_left _ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  · conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    apply Real.rpow_le_rpow_of_exponent_le <;> norm_cast <;> grind
  · split_ifs <;> positivity [residueClass_nonneg a n]

private lemma lim_P (a : ZMod q) (ha : IsUnit a) :
    Tendsto (fun u : ℝ ↦ u * (∑' n, termP a u n)) (𝓝[>] 0) (𝓝 (q.totient : ℝ)⁻¹) := by
  let C := ∑' n : ℕ, (if n.Prime then 0 else residueClass a n) / n
  have hN {u : ℝ} (hu : 0 < u) :=
    Summable.of_nonneg_of_le (termN_nonneg a u) (termN_le a hu) (summable_residueClass_non_primes_div a)
  have hu : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hNZ : Tendsto (fun u : ℝ ↦ u * (∑' n, termN a u n)) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero' (g := fun u : ℝ ↦ u*C)
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      exact mul_nonneg hu.le (tsum_nonneg (termN_nonneg a u))
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      exact mul_le_mul_of_nonneg_left ((hN hu).tsum_le_tsum (termN_le a hu)
        (summable_residueClass_non_primes_div a)) hu.le
    · simpa using hu.mul_const C
  have h := (lim_all a ha).sub hNZ
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  rw [← mul_sub]; congr 1
  rw [sub_eq_iff_eq_add, ← (summable_P a hu).tsum_add (hN hu)]
  refine tsum_congr fun n ↦ ?_
  rw [termP_eq, termN]; split_ifs <;> simp

private noncomputable def energy (a : ZMod q) (u : ℝ) : ℝ := ∑' n, termP a u n

private lemma lim_k (a : ZMod q) (ha : IsUnit a) (k : ℕ) (hk : 0 < k) :
    Tendsto (fun u : ℝ ↦ u * energy a (u*k)) (𝓝[>] 0) (𝓝 ((q.totient : ℝ)⁻¹ / k)) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hu : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hkU : Tendsto (fun u : ℝ ↦ u*k) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hu.mul_const (k:ℝ), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    exact mul_pos hu hk'
  convert ((lim_P a ha).comp hkU).div_const (k:ℝ) using 1
  ext1 u
  dsimp only [Function.comp_apply, energy]
  field_simp

private lemma pos_comb (a : ZMod q) (ha : IsUnit a) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, 0 <
      -(3/32 : ℝ) * energy a u + (7/8) * energy a (u*2) - energy a (u*3) := by
  have h1 := (lim_P a ha).const_mul (-(3/32 : ℝ))
  have h2 := (lim_k a ha 2 (by decide)).const_mul (7/8 : ℝ)
  have h3 := lim_k a ha 3 (by decide)
  have h := h1.add h2 |>.sub h3
  norm_num1 at h
  have hφ : 0 < (q.totient : ℝ)⁻¹ := by exact inv_pos.mpr (Nat.cast_pos.mpr q.totient.pos_of_neZero)
  have hlim : 0 < -(3/32 : ℝ) * (q.totient : ℝ)⁻¹ + (7/8)*((q.totient : ℝ)⁻¹ / 2) - (q.totient : ℝ)⁻¹ / 3 := by linarith
  filter_upwards [h.eventually_const_lt hlim, self_mem_nhdsWithin] with u h hpos
  change 0 < u at hpos
  change 0 < -(3/32 : ℝ) * (u * energy a u) + 7/8 * (u * energy a (u*2)) - u * energy a (u*3) at h
  by_contra! hh
  nlinarith only [h, mul_nonpos_of_nonneg_of_nonpos hpos.le hh]

private lemma kernel_eq (a : ZMod q) (u : ℝ) (n : ℕ) :
    -(3/32 : ℝ) * termP a u n + 7/8 * termP a (u*2) n - termP a (u*3) n =
      weight a n * ((n : ℝ) ^ (-u)) * ((n : ℝ) ^ (-u) - 1/8) * (3/4 - (n : ℝ) ^ (-u)) := by
  simp only [termP]
  rw [show -(u*2) = (-u)*(2:ℝ) by ring, show -(u*3) = (-u)*(3:ℝ) by ring,
    Real.rpow_mul (Nat.cast_nonneg n) (-u) 2, Real.rpow_mul (Nat.cast_nonneg n) (-u) 3]
  norm_cast
  ring

private lemma exists_at_scale (a : ZMod q) (ha : IsUnit a) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∃ n : ℕ, n.Prime ∧ (n : ZMod q) = a ∧
      (1/8 : ℝ) < (n : ℝ)^(-u) ∧ (n : ℝ)^(-u) < 3/4 := by
  filter_upwards [pos_comb a ha, self_mem_nhdsWithin] with u hu (hu' : 0 < u)
  have hS : 0 < ∑' n, (-(3/32 : ℝ) * termP a u n + 7/8 * termP a (u*2) n - termP a (u*3) n) := by
    have hs₁ := (summable_P a hu').mul_left (-(3/32 : ℝ))
    have hs₂ := (summable_P a (u := u*2) (by positivity)).mul_left (7/8 : ℝ)
    have hs₃ := summable_P a (u := u*3) (by positivity)
    rw [(hs₁.add hs₂).tsum_sub hs₃, hs₁.tsum_add hs₂, tsum_mul_left, tsum_mul_left]
    exact hu
  have hex : ∃ n, 0 < -(3/32 : ℝ) * termP a u n + 7/8 * termP a (u*2) n - termP a (u*3) n := by
    by_contra! hn
    exact (not_le.mpr hS) (tsum_nonpos hn)
  obtain ⟨n, hn⟩ := hex
  rw [kernel_eq] at hn
  by_cases hpr : n.Prime <;> by_cases ha' : (n : ZMod q) = a
  all_goals try solve | simp [weight, residueClass, hpr, ha'] at hn
  refine ⟨n, hpr, ha', ?_, ?_⟩ <;>
    have hfac : 0 ≤ weight a n * ((n : ℝ)^(-u)) := by
      unfold weight; simp only [hpr, if_true]; positivity [residueClass_nonneg a n]
  · by_contra! h
    exact hn.not_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hfac (by linarith)) (by linarith))
  · by_contra! h
    exact hn.not_ge (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hfac (by linarith)) (by linarith))

/-- Every sufficiently large multiplicative interval with logarithmic ratio 8 contains a
prime in any given reduced residue class. -/
theorem eventually_exists_prime_between (a : ZMod q) (ha : IsUnit a) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (p : ZMod q) = a ∧ x < p ∧ (p : ℝ) < x^8 := by
  let u := fun x : ℝ ↦ Real.log (4/3 : ℝ) / Real.log x
  have hlog : 0 < Real.log (4/3 : ℝ) := Real.log_pos (by norm_num)
  have hU : Tendsto u atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_log_atTop.const_div_atTop _, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos hlog (Real.log_pos hx)
  filter_upwards [hU.eventually (exists_at_scale a ha), eventually_gt_atTop (1 : ℝ)] with x h hx
  obtain ⟨p, hp, hap, hp'low, hp'hi⟩ := h
  have hx' : 0 < x := by linarith
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have huneg : -u x < 0 := neg_neg_of_pos (div_pos hlog (Real.log_pos hx))
  have hz : x ^ (-u x) = 3/4 := by
    rw [Real.rpow_def_of_pos hx']
    have hlg : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    dsimp [u]; rw [show Real.log x * -(Real.log (4/3)/Real.log x) = -Real.log (4/3) by field_simp]
    rw [Real.exp_neg, Real.exp_log (by norm_num : 0 < (4/3 : ℝ))]; norm_num
  refine ⟨p, hp, hap, ?_, ?_⟩
  · exact (Real.rpow_lt_rpow_iff_of_neg hp' hx' huneg).mp (hz ▸ hp'hi)
  · apply (Real.rpow_lt_rpow_iff_of_neg (pow_pos hx' 8) hp' huneg).mp
    have he : (x^8)^(-u x) = (x^(-u x))^8 := by
      rw [← Real.rpow_natCast_mul hx'.le, mul_comm, Real.rpow_mul hx'.le, Real.rpow_natCast]
    rw [he, hz]; norm_num1; linarith

end Erdos66.PrimeInterval
