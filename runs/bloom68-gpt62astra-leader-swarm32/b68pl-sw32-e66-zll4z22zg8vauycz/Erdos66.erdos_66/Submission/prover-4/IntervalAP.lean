import FormalConjecturesUtil

/-! Prime values in prescribed relative intervals on a logarithmic scale. -/

open Complex LSeries DirichletCharacter Filter Topology MeasureTheory Set
open scoped LSeries.notation Polynomial
open ArithmeticFunction ArithmeticFunction.vonMangoldt

namespace Erdos66Template

private noncomputable def primeWeight {q : ℕ} (a : ZMod q) (n : ℕ) : ℝ :=
  if n.Prime then residueClass a n else 0

private lemma primeWeight_nonneg {q : ℕ} (a : ZMod q) (n : ℕ) : 0 ≤ primeWeight a n := by
  simp only [primeWeight]
  split_ifs; exacts [residueClass_nonneg a n, le_rfl]

private lemma primeWeight_le {q : ℕ} (a : ZMod q) (n : ℕ) : primeWeight a n ≤ residueClass a n := by
  simp only [primeWeight]
  split_ifs; exacts [le_rfl, residueClass_nonneg a n]

private lemma summable_primeWeight_rpow {q : ℕ} (a : ZMod q) {s : ℝ} (hs : 1 < s) :
    Summable fun n : ℕ ↦ primeWeight a n / (n:ℝ)^s := by
  have h := summable_real_of_abscissaOfAbsConv_lt <|
    (abscissaOfAbsConv_residueClass_le_one a).trans_lt <| mod_cast hs
  exact Summable.of_nonneg_of_le (fun n ↦ by positivity [primeWeight_nonneg a n])
    (fun n ↦ by gcongr; exact primeWeight_le a n) h

private lemma real_series_aux {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) {x : ℝ} (hx : 1 < x) :
    ∑' n : ℕ, residueClass a n / (n : ℝ) ^ x =
      (LFunctionResidueClassAux a x).re + (q.totient : ℝ)⁻¹ / (x - 1) := by
  refine ofReal_injective ?_
  simp only [ofReal_tsum, ofReal_div, ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast,
    ofReal_add, ofReal_inv, ofReal_sub, ofReal_one]
  simp_rw [← LFunctionResidueClassAux_real ha hx,
    eqOn_LFunctionResidueClassAux ha (Set.mem_ofPred.mpr (ofReal_re x ▸ hx)), sub_add_cancel,
    LSeries, term]
  refine tsum_congr fun n ↦ ?_
  split_ifs with hn
  · simp only [hn, residueClass_apply_zero, ofReal_zero, zero_div]
  · rfl

private lemma abs_prime_err_bound {q : ℕ} (a : ZMod q) :
    ∃ C : ℝ, ∀ x : ℝ, 1 < x →
      |(∑' n : ℕ, residueClass a n / (n:ℝ)^x) -
       (∑' n : ℕ, primeWeight a n / (n:ℝ)^x)| ≤ C := by
  classical
  let v (n : ℕ) : ℝ := if n.Prime then 0 else residueClass a n
  have hv (n : ℕ) : 0 ≤ v n := by
    dsimp [v]; split_ifs; exacts [le_rfl, residueClass_nonneg a n]
  have hsum := summable_residueClass_non_primes_div a
  change Summable (fun n : ℕ ↦ v n / (n:ℝ)) at hsum
  refine ⟨∑' n : ℕ, v n / (n:ℝ), ?_⟩
  intro x hx
  have hle (n : ℕ) : v n / (n:ℝ)^x ≤ v n / (n:ℝ) := by
    rcases n with _ | n
    · simp [v, residueClass_apply_zero]
    · apply div_le_div_of_nonneg_left (hv _) (by positivity)
      nth_rw 1 [← Real.rpow_one (n+1:ℕ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.le_add_left 1 n) hx.le
  have hvsum := hsum.of_nonneg_of_le (fun n ↦ by positivity [hv n] : ∀ n : ℕ, 0 ≤ v n / (n:ℝ)^x) hle
  have hps := summable_primeWeight_rpow a hx
  have he (n : ℕ) : residueClass a n / (n:ℝ)^x = primeWeight a n / (n:ℝ)^x + v n / (n:ℝ)^x := by
    by_cases hn : n.Prime <;> simp [primeWeight,v,hn]
  simp_rw [he]
  rw [hps.tsum_add hvsum, add_sub_cancel_left, abs_of_nonneg (tsum_nonneg fun n ↦ by positivity [hv n])]
  exact hvsum.tsum_le_tsum hle hsum

private theorem primeMoment {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ ↦ (∑' n : ℕ, primeWeight a n / (n:ℝ)^(1+c/T)) / T)
      atTop (𝓝 ((q.totient : ℝ)⁻¹ / c)) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (LFunctionResidueClassAux a x).re) (Set.Icc 1 2) :=
    continuous_re.continuousOn.comp (t := Set.univ) (continuousOn_LFunctionResidueClassAux a)
      (fun ⦃x⦄ _ ↦ trivial) |>.comp continuous_ofReal.continuousOn fun x hx ↦ by
        simpa only [Set.mem_ofPred_eq, ofReal_re] using hx.1
  obtain ⟨A, hA⟩ := bddAbove_def.mp <| IsCompact.bddAbove_image isCompact_Icc (continuous_abs.comp_continuousOn hcont)
  obtain ⟨B, hB⟩ := abs_prime_err_bound a
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall (fun _ ↦ norm_nonneg _)) (g := fun T : ℝ ↦ (B+A)/T)
  · filter_upwards [eventually_gt_atTop c] with T hT
    have ht : 0 < T := hc.trans hT
    let x := 1+c/T
    have hx : 1 < x := by dsimp [x]; linarith [div_pos hc ht]
    have hx2 : x ≤ 2 := by dsimp [x]; linarith [(div_lt_one ht).mpr hT]
    let l := ∑' n : ℕ, residueClass a n / (n:ℝ)^x
    let l' := ∑' n : ℕ, primeWeight a n / (n:ℝ)^x
    have h₁ := hA _ (Set.mem_image_of_mem _ (show x ∈ Icc 1 2 from ⟨hx.le,hx2⟩))
    change |(LFunctionResidueClassAux a x).re| ≤ A at h₁
    have h₂ : |l' - l| ≤ B := by rw [abs_sub_comm]; exact hB x hx
    have he : l = (LFunctionResidueClassAux a x).re + (q.totient : ℝ)⁻¹ * T / c := by
      dsimp [l]
      rw [real_series_aux ha hx, show x-1=c/T by dsimp [x]; ring]
      field_simp
    change ‖l'/T - (q.totient : ℝ)⁻¹ / c‖ ≤ (B+A)/T
    rw [Real.norm_eq_abs, show l'/T-(q.totient : ℝ)⁻¹ / c = (l'-l+(LFunctionResidueClassAux a x).re)/T by
      rw [he]; field_simp; ring, abs_div, abs_of_pos ht]
    exact div_le_div_of_nonneg_right ((abs_add_le ..).trans <| add_le_add h₂ h₁) ht.le
  · simpa [div_eq_mul_inv] using tendsto_const_nhds.mul tendsto_inv_atTop_zero (a := B + A)

private lemma exists_poly_minorant {l u : ℝ} (hl : 0 ≤ l) (hlu : l < u) (hu : u ≤ 1) :
    ∃ P : Polynomial ℝ, 0 < ∫ x in (0:ℝ)..1, P.eval x ∧
      ∀ x ∈ Icc (0:ℝ) 1, 0 < P.eval x → x ∈ Ioo l u := by
  let f : ℝ → ℝ := fun x ↦ max 0 (min (x-l) (u-x))
  have hc : Continuous f := by dsimp [f]; fun_prop
  let A := ∫ x in (0:ℝ)..1, f x
  have hA : 0 < A := by
    apply intervalIntegral.integral_pos (by norm_num) hc.continuousOn (fun x _ ↦ le_max_left ..)
    refine ⟨(l+u)/2, ⟨by linarith, by linarith⟩, ?_⟩
    dsimp [f]; grw [lt_min (by linarith : 0 < (l+u)/2-l) (by linarith : 0 < u-(l+u)/2)]
    simp
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hc.continuousOn (A/4) (by positivity)
  refine ⟨p - Polynomial.C (A/4), ?_, ?_⟩
  · have H := intervalIntegral.integral_mono_on zero_le_one (μ := volume)
      (hc.sub (continuous_const (y := A/2)) |>.intervalIntegrable 0 1)
      ((p - Polynomial.C (A/4)).continuous.intervalIntegrable 0 1)
      (fun x hx ↦ show f x - A/2 ≤ (p - Polynomial.C (A/4)).eval x from by
        simp only [Polynomial.eval_sub, Polynomial.eval_C]
        linarith [(abs_lt.mp <| hp x hx).1])
    simp only [Pi.sub_apply] at H
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable ..) intervalIntegrable_const,
      intervalIntegral.integral_const] at H
    simp only [sub_zero, one_smul] at H
    change A - A/2 ≤ _ at H
    linarith
  · intro x hx hpx
    have hh := (abs_lt.mp <| hp x hx).2
    simp only [Polynomial.eval_sub, Polynomial.eval_C] at hpx
    have hf : 0 < f x := by linarith
    dsimp [f] at hf
    simp only [lt_sup_iff, lt_self_iff_false, false_or, lt_inf_iff] at hf
    exact ⟨by linarith [hf.1],by linarith [hf.2]⟩

private noncomputable def signal (T : ℝ) (n : ℕ) : ℝ := (n:ℝ)^(-(1/T))

private noncomputable def testTerm {q : ℕ} (a : ZMod q) (P : Polynomial ℝ) (T : ℝ) (n : ℕ) : ℝ :=
  primeWeight a n / (n:ℝ)^(1+1/T) * P.eval (signal T n)

private lemma test_monomial {q : ℕ} (a : ZMod q) (T b : ℝ) (k n : ℕ) :
    testTerm a (Polynomial.monomial k b) T n = b * (primeWeight a n / (n:ℝ)^(1+(k+1)/T)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [testTerm, primeWeight]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hw : (signal T n)^k / (n:ℝ)^(1+1/T) = 1 / (n:ℝ)^(1+(k+1)/T) := by
    rw [signal, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le, ← Real.rpow_sub hn', one_div ((n:ℝ)^(1+(k+1)/T)),
      ← Real.rpow_neg hn'.le]
    congr 1
    ring
  simp only [testTerm, Polynomial.eval_monomial]
  calc _ = b * primeWeight a n * ((signal T n)^k / (n:ℝ)^(1+1/T)) := by ring
       _ = _ := by rw [hw]; ring

private theorem primePolyMoment {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) (P : Polynomial ℝ) :
    (∀ T : ℝ, 0 < T → Summable (testTerm a P T)) ∧
    Tendsto (fun T : ℝ ↦ (∑' n : ℕ, testTerm a P T n) / T)
      atTop (𝓝 ((q.totient : ℝ)⁻¹ * ∫ x in (0:ℝ)..1, P.eval x)) := by
  refine P.induction_on' ?_ ?_
  · intro P Q hp hq'
    have he T n : testTerm a (P+Q) T n = testTerm a P T n + testTerm a Q T n := by
      simp only [testTerm, Polynomial.eval_add, mul_add]
    constructor
    · intro T hT
      change Summable fun n ↦ testTerm a (P+Q) T n
      simpa only [he] using (hp.1 T hT).add (hq'.1 T hT)
    · simp only [Polynomial.eval_add]
      rw [intervalIntegral.integral_add (P.continuous.intervalIntegrable ..) (Q.continuous.intervalIntegrable ..), mul_add]
      apply (hp.2.add hq'.2).congr' _
      filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
      simp only [he, (hp.1 T hT).tsum_add (hq'.1 T hT), add_div]
  · intro k b
    have hc : 0 < (k:ℝ)+1 := by positivity
    constructor
    · intro T hT
      change Summable fun n ↦ testTerm a (Polynomial.monomial k b) T n
      simp only [test_monomial]
      exact (summable_primeWeight_rpow a (by linarith [div_pos hc hT] : 1 < 1+(k+1)/T)).mul_left _
    · simp only [test_monomial, tsum_mul_left, Polynomial.eval_monomial,
        intervalIntegral.integral_const_mul, integral_pow, one_pow, pow_succ, mul_zero, sub_zero, mul_div_assoc]
      convert (primeMoment a ha hc).const_mul b using 2; ring

/-- In a fixed reduced residue class, every large logarithmic scale contains
prime logarithms between any two prescribed (positive) multiples of the scale. -/
theorem eventually_prime_log_interval {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    ∀ᶠ T : ℝ in atTop, ∃ n : ℕ, n.Prime ∧ (n : ZMod q) = a ∧
      α*T < Real.log n ∧ Real.log n < β*T := by
  obtain ⟨P,hI,hout⟩ := exists_poly_minorant
    (Real.exp_pos (-β)).le (Real.exp_lt_exp.mpr (neg_lt_neg hαβ)) (Real.exp_le_one_iff.mpr (by linarith : -α ≤ 0))
  have hm := (primePolyMoment a ha P).2
  have hpos : 0 < (q.totient : ℝ)⁻¹ * ∫ x in (0:ℝ)..1, P.eval x :=
    mul_pos (inv_pos.mpr <| by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)) hI
  filter_upwards [((tendsto_order.mp hm).1 0 hpos), eventually_gt_atTop (0:ℝ)] with T hsT hT
  obtain ⟨n,hn⟩ : ∃ n : ℕ, 0 < testTerm a P T n := by
    by_contra! h
    exact (not_le_of_gt hsT) <| div_nonpos_of_nonpos_of_nonneg (tsum_nonpos h) hT.le
  have hpw : 0 < primeWeight a n := by
    by_contra! h
    have h0 := h.antisymm (primeWeight_nonneg a n)
    simp [testTerm, h0] at hn
  have pn : n.Prime := by by_contra hn'; simp [primeWeight, hn'] at hpw
  have na : (n : ZMod q) = a := by by_contra hn'; simp [primeWeight, pn, residueClass, hn'] at hpw
  have hnp : 0 < (n:ℝ) := Nat.cast_pos.mpr pn.pos
  have hs : signal T n = Real.exp (-(Real.log n / T)) := by
    rw [signal, Real.rpow_def_of_pos hnp]; congr 1; ring
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast pn.one_lt.le
  have hlie : signal T n ∈ Icc 0 1 := by
    rw [hs]; refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
    exact neg_nonpos.mpr (div_nonneg (Real.log_nonneg hn1) hT.le)
  have hx : 0 < P.eval (signal T n) := pos_of_mul_pos_right hn (div_nonneg hpw.le (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  obtain ⟨h₁,h₂⟩ := hout _ hlie hx
  rw [hs, Real.exp_lt_exp, neg_lt_neg_iff] at h₁ h₂
  exact ⟨n,pn,na,(lt_div_iff₀ hT).mp h₂, (div_lt_iff₀ hT).mp h₁⟩

/-- A prime in any reduced residue class can be found between `x^α` and `x^β`
for every sufficiently large real `x`. -/
theorem eventually_prime_power_interval {q a : ℕ} (hq : q ≠ 0) (ha : a.Coprime q)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    ∀ᶠ x : ℝ in atTop, ∃ n : ℕ, n.Prime ∧ n ≡ a [MOD q] ∧ x^α < n ∧ (n:ℝ) < x^β := by
  let _ : NeZero q := ⟨hq⟩
  have hau : IsUnit (a : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    exact ha
  have h := Real.tendsto_log_atTop.eventually (eventually_prime_log_interval hau hα hαβ)
  filter_upwards [h, eventually_gt_atTop (0:ℝ)] with x h x0
  obtain ⟨n,pn,hna,h₁,h₂⟩ := h
  refine ⟨n,pn, (ZMod.natCast_eq_natCast_iff ..).mp hna, ?_, ?_⟩
  · rw [Real.rpow_def_of_pos x0, ← Real.exp_log (by exact_mod_cast pn.pos : 0 < (n:ℝ)),
      Real.exp_lt_exp, mul_comm]; exact h₁
  · rw [Real.rpow_def_of_pos x0, ← Real.exp_log (by exact_mod_cast pn.pos : 0 < (n:ℝ)),
      Real.exp_lt_exp, mul_comm]; exact h₂

end Erdos66Template

