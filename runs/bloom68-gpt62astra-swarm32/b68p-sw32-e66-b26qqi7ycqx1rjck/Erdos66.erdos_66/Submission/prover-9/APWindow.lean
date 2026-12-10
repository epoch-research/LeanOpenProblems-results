import FormalConjecturesUtil

/-!
# A uniform power window for primes in a fixed reduced residue class

A positive test on an annulus in logarithmic scale uses only the pole on the real axis.
The cutoff may depend on the residue class, but the exponent 8 does not.
-/

namespace Erdos66.APWindow

open Filter ArithmeticFunction vonMangoldt Complex LSeries
open scoped Topology LSeries.notation

private theorem full_bounds {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ∃ C : ℝ, ∀ x ∈ Set.Ioc (1 : ℝ) 2,
      |(∑' n, residueClass a n / (n : ℝ) ^ x) - (q.totient : ℝ)⁻¹ / (x - 1)| ≤ C := by
  have H {x : ℝ} (hx : 1 < x) :
      ∑' n, residueClass a n / (n : ℝ) ^ x =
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
  have hc : ContinuousOn (fun x : ℝ ↦ (LFunctionResidueClassAux a x).re) (Set.Icc 1 2) :=
    continuous_re.continuousOn.comp (t := Set.univ) (continuousOn_LFunctionResidueClassAux a)
      (fun ⦃x⦄ _ ↦ trivial) |>.comp continuous_ofReal.continuousOn fun _ hx ↦ by
        simpa only [Set.mem_ofPred_eq, ofReal_re] using hx.1
  obtain ⟨C,hC⟩ := bddAbove_def.mp <| IsCompact.bddAbove_image isCompact_Icc hc.abs
  refine ⟨C, fun x hx ↦ ?_⟩
  rw [H hx.1, add_sub_cancel_right]
  exact hC _ ⟨x, ⟨hx.1.le, hx.2⟩, rfl⟩

/-- There is a prime in the reduced class in every large exponential window. -/
theorem exists_prime_exp_window {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ∀ᶠ t : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (p : ZMod q) = a ∧
      (5/4 : ℝ)^t < p ∧ (p : ℝ) < (5 : ℝ)^t := by
  obtain ⟨C,hC⟩ := full_bounds ha
  let E := ∑' n : ℕ, (if n.Prime then 0 else residueClass a n) / (n : ℝ)
  let c := (q.totient : ℝ)⁻¹
  have hc : 0 < c := inv_pos.mpr (mod_cast q.totient.pos_of_neZero)
  filter_upwards [eventually_gt_atTop (3 : ℝ), eventually_gt_atTop (150 * (E + 3*|C|) / c)] with t ht ht'
  have t0 : 0 < t := by linarith
  have hT : 150 * (E + 3*|C|) < t * c := (div_lt_iff₀ hc).mp ht'
  let F : ℝ → ℕ → ℝ := fun j n ↦ residueClass a n / (n : ℝ) ^ (1 + j/t)
  have hFs (j : ℝ) (hj : 0 < j) : Summable (F j) := by
    refine summable_real_of_abscissaOfAbsConv_lt ((abscissaOfAbsConv_residueClass_le_one a).trans_lt ?_)
    exact_mod_cast (by positivity : 0 < j/t) |> (fun h ↦ (lt_add_of_pos_right (1:ℝ) h))
  have hB (j : ℝ) (hj : 0 < j) (hj' : j ≤ 3) :
      |(∑' n, F j n) - c * t / j| ≤ C := by
    have hx : (1+j/t:ℝ) ∈ Set.Ioc 1 2 := ⟨by rw [lt_add_iff_pos_right]; positivity, by
      have := (div_lt_one t0).mpr (hj'.trans_lt ht); linarith⟩
    have h := hC (1+j/t) hx
    change |(∑' n, F j n) - c / (1+j/t-1)| ≤ C at h
    rw [add_sub_cancel_left] at h
    simpa only [div_div_eq_mul_div] using h
  let W : ℕ → ℝ := fun n ↦ F 2 n - F 3 n - (4/25) * F 1 n
  have hw : Summable W := ((hFs 2 (by norm_num)).sub (hFs 3 (by norm_num))).sub
      ((hFs 1 (by norm_num)).mul_left _)
  have hW : E < ∑' n, W n := by
    simp only [W, Summable.tsum_sub ((hFs 2 (by norm_num)).sub (hFs 3 (by norm_num)))
      ((hFs 1 (by norm_num)).mul_left _), (hFs 2 (by norm_num)).tsum_sub (hFs 3 (by norm_num)), tsum_mul_left]
    have hb₁ := abs_le.mp (hB 1 (by norm_num) (by norm_num))
    have hb₂ := abs_le.mp (hB 2 (by norm_num) (by norm_num))
    have hb₃ := abs_le.mp (hB 3 (by norm_num) (by norm_num))
    linarith [le_abs_self C]
  obtain ⟨p,pp,hp⟩ : ∃ p : ℕ, p.Prime ∧ 0 < W p := by
    by_contra! hn
    refine (not_le.mpr hW) (hw.tsum_le_tsum (fun n ↦ ?_) (summable_residueClass_non_primes_div a))
    split_ifs with pn
    · simpa only [zero_div] using hn n pn
    · rcases n.eq_zero_or_pos with rfl | hn0
      · simp [W,F]
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      have h0 : (0 : ℝ) < n := by exact_mod_cast hn0
      have hfn (j : ℝ) : 0 ≤ F j n := div_nonneg (residueClass_nonneg a _) (Real.rpow_nonneg h0.le _)
      refine (show W n ≤ F 2 n by dsimp [W]; linarith [hfn 3, hfn 1]).trans ?_
      exact div_le_div_of_nonneg_left (residueClass_nonneg a _) h0 (by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1 (show (1:ℝ) ≤ 1+2/t by linarith [div_pos (by norm_num : (0:ℝ)<2) t0]))
  have pp0 : (0 : ℝ) < p := by exact_mod_cast pp.pos
  have ap : (p : ZMod q) = a := by
    by_contra e
    simp [W,F,residueClass, e] at hp
  refine ⟨p,pp,ap,?_⟩
  let z := ((p:ℝ)^(1/t:ℝ))⁻¹
  have hzc : (0:ℝ) < z := by dsimp [z]; positivity
  have hf (j : ℕ) : F j p = (residueClass a p / p) * z^j := by
    dsimp [F,z]
    rw [Real.rpow_add pp0, Real.rpow_one, inv_pow, ← Real.rpow_mul_natCast pp0.le]
    rw [show (1/t:ℝ) * j = j/t by ring]
    ring
  have hw' : 0 < (residueClass a p / (p:ℝ)) * z * (z-(1/5:ℝ)) * ((4/5:ℝ)-z) := by
    have h₁ := hf 1; have h₂ := hf 2; have h₃ := hf 3
    norm_num only [Nat.cast_one,Nat.cast_ofNat] at h₁ h₂ h₃
    dsimp only [W] at hp
    rw [h₁,h₂,h₃] at hp
    linarith
  have hz1 : (1/5 : ℝ) < z ∧ z < 4/5 := by
    have hR : 0 ≤ residueClass a p / (p:ℝ) := div_nonneg (residueClass_nonneg ..) pp0.le
    by_cases ha : z ≤ 1/5
    · have hbad := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hR hzc.le) (sub_nonpos.mpr ha)) (show 0 ≤ 4/5-z by linarith)
      linarith
    · by_cases hb : 4/5 ≤ z
      · have hbad := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hR hzc.le)
          (show 0 ≤ z-1/5 by linarith)) (sub_nonpos.mpr hb)
        linarith
      · exact ⟨lt_of_not_ge ha, lt_of_not_ge hb⟩
  have hzpow : z⁻¹ ^ t = (p:ℝ) := by
    dsimp [z]; rw [inv_inv, ← Real.rpow_mul pp0.le, one_div_mul_cancel t0.ne', Real.rpow_one]
  rw [← hzpow]
  constructor <;> apply Real.rpow_lt_rpow _ _ t0
  · norm_num
  · rw [lt_inv_comm₀ (by norm_num) hzc, show (5/4:ℝ)⁻¹=4/5 by norm_num]
    exact hz1.2
  · positivity
  · rw [inv_lt_comm₀ hzc (by norm_num), show (5:ℝ)⁻¹=1/5 by norm_num]
    exact hz1.1

/-- A weak AP prime gap bound derived without the prime number theorem. -/
theorem eventually_prime_between_self_and_pow_eight {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (p : ZMod q) = a ∧ x < p ∧ (p : ℝ) < x^8 := by
  let b := Real.log (5/4 : ℝ)
  have hb : 0 < b := Real.log_pos (by norm_num)
  have ht : Tendsto (fun x : ℝ ↦ Real.log x / b) atTop atTop := Real.tendsto_log_atTop.atTop_div_const hb
  filter_upwards [ht.eventually (exists_prime_exp_window ha), eventually_gt_atTop (1:ℝ)] with x hx h1
  obtain ⟨p,pp,hp,hx,hy⟩ := hx
  have x0 := lt_trans zero_lt_one h1
  have he : (5/4:ℝ)^(Real.log x / b) = x := by
    rw [Real.rpow_def_of_pos (by norm_num), show Real.log (5/4) * (Real.log x / b) = Real.log x by
      change b * (_ / b) = _; field_simp, Real.exp_log x0]
  refine ⟨p,pp,hp,?_,hy.trans_le ?_⟩
  · simpa only [he] using hx
  · have te : 0 ≤ Real.log x / b := div_nonneg (Real.log_nonneg h1.le) hb.le
    have := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 5) (by norm_num : (5:ℝ) ≤ (5/4:ℝ)^8) te
    refine this.trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), he, Real.rpow_natCast]

end Erdos66.APWindow
