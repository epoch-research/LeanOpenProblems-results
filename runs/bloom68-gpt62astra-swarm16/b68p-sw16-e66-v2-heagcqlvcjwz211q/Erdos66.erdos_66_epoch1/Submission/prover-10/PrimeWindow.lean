import FormalConjecturesUtil

/-! # A prime in a logarithmic window in any prescribed reduced residue class -/

namespace Erdos66.PrimeWindow

open Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt Complex LSeries
open scoped LSeries.notation

variable {q : ℕ} [NeZero q] (a : ZMod q)

private noncomputable def ps (s : ℝ) (n : ℕ) : ℝ :=
  (if n.Prime then residueClass a n else 0) / (n : ℝ) ^ s

private noncomputable def nps (s : ℝ) (n : ℕ) : ℝ :=
  (if n.Prime then 0 else residueClass a n) / (n : ℝ) ^ s

omit [NeZero q] in
private lemma sum_ps {s : ℝ} (hs : 1 < s) : Summable (ps a s) := by
  have h := summable_real_of_abscissaOfAbsConv_lt <|
    (abscissaOfAbsConv_residueClass_le_one a).trans_lt (show 1 < (s : EReal) by exact_mod_cast hs)
  refine h.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
  · unfold ps; positivity [residueClass_nonneg a n]
  · unfold ps; split_ifs <;> simp [residueClass_nonneg a n, div_nonneg, Real.rpow_nonneg]

omit [NeZero q] in
private lemma sum_nps {s : ℝ} (hs : 1 < s) : Summable (nps a s) := by
  have h := summable_real_of_abscissaOfAbsConv_lt <|
    (abscissaOfAbsConv_residueClass_le_one a).trans_lt (show 1 < (s : EReal) by exact_mod_cast hs)
  refine h.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
  · unfold nps; positivity [residueClass_nonneg a n]
  · unfold nps; split_ifs <;> simp [residueClass_nonneg a n, div_nonneg, Real.rpow_nonneg]

private lemma sum_residue_real (ha : IsUnit a) {x : ℝ} (hx : 1 < x) :
    ∑' n : ℕ, residueClass a n / (n : ℝ) ^ x =
      (LFunctionResidueClassAux a x).re + (q.totient : ℝ)⁻¹ / (x - 1) := by
  refine ofReal_injective ?_
  simp only [ofReal_tsum, ofReal_div, ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast,
    ofReal_add, ofReal_inv, ofReal_one, ofReal_sub]
  simp_rw [← LFunctionResidueClassAux_real ha hx,
    eqOn_LFunctionResidueClassAux ha <| Set.mem_ofPred.mpr (ofReal_re x ▸ hx), sub_add_cancel,
    LSeries, term]
  refine tsum_congr fun n ↦ ?_
  split_ifs with hn
  · simp [hn]
  · rfl

private lemma pole_scaled (ha : IsUnit a) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t : ℝ ↦ t * ∑' n, ps a (1 + k*t) n) (𝓝[>] 0)
      (𝓝 ((q.totient : ℝ)⁻¹ / k)) := by
  have ht : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hs : Tendsto (fun t : ℝ ↦ 1+k*t) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (ht.const_mul k)
  have hc : Tendsto (fun t : ℝ ↦ ((1+k*t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[{s : ℂ | 1 ≤ s.re}] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [Function.comp_def] using continuous_ofReal.continuousAt.tendsto.comp hs
    · filter_upwards [hpos] with t h
      simp only [ofReal_re, le_add_iff_nonneg_right]; positivity
  have haux := continuous_re.continuousAt.tendsto.comp <| ((continuousOn_LFunctionResidueClassAux a).continuousWithinAt
    (show (1:ℂ) ∈ {s : ℂ | 1 ≤ s.re} by simp)).tendsto.comp hc
  have hz : Tendsto (fun t : ℝ ↦ t*(LFunctionResidueClassAux a (1+k*t : ℝ)).re) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mul haux
  let C := ∑' n : ℕ, (if n.Prime then 0 else residueClass a n) / n
  have nps_bound (t : ℝ) (ht' : 0 < t) : ∑' n, nps a (1+k*t) n ≤ C := by
    apply Summable.tsum_le_tsum _ (sum_nps _ (by linarith [mul_pos hk ht'])) (summable_residueClass_non_primes_div a)
    intro n
    by_cases hn : n = 0
    · simp [nps, hn]
    · unfold nps
      refine div_le_div_of_nonneg_left (by positivity [residueClass_nonneg a n])
        (by exact_mod_cast Nat.pos_iff_ne_zero.mpr hn) ?_
      conv_lhs => rw [← Real.rpow_one (n:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
        (by linarith [mul_pos hk ht'])
  have hz' : Tendsto (fun t : ℝ ↦ t * ∑' n, nps a (1 + k*t) n) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (show Tendsto (fun t : ℝ ↦ t*C) (𝓝[>] 0) (𝓝 0) by simpa using ht.mul_const C)
    · filter_upwards [hpos] with t h
      exact mul_nonneg h.le (tsum_nonneg fun n ↦ by unfold nps; positivity [residueClass_nonneg a n])
    · filter_upwards [hpos] with t h
      exact mul_le_mul_of_nonneg_left (nps_bound t h) h.le
  have hhlim := (hz.add_const ((q.totient : ℝ)⁻¹ / k)).sub hz'
  simp only [zero_add, sub_zero] at hhlim
  refine hhlim.congr' ?_
  · filter_upwards [hpos] with t h
    have h1 : 1 < 1 + k*t := by linarith [mul_pos hk h]
    have hh := (sum_ps a h1).tsum_add (sum_nps a h1)
    have hr : ∑' n : ℕ, (ps a (1+k*t) n + nps a (1+k*t) n) = ∑' n : ℕ, residueClass a n / (n:ℝ)^(1+k*t) := by
      apply tsum_congr; intro n; by_cases hp : n.Prime <;> simp [ps, nps, hp]
    rw [hr, sum_residue_real a ha h1] at hh
    field_simp [hk.ne', h.ne'] at hh ⊢
    linarith

private lemma window_moment (ha : IsUnit a) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ p : ℕ, p.Prime ∧ (p : ZMod q) = a ∧
      (1 / 8 : ℝ) < (p : ℝ) ^ (-t) ∧ (p : ℝ) ^ (-t) < 7 / 8 := by
  have hp := pole_scaled a ha (k := 3) (by norm_num)
  have hq := pole_scaled a ha (k := 2) (by norm_num)
  have hr := pole_scaled a ha (k := 1) (by norm_num)
  have hpos : 0 < ((q.totient : ℝ)⁻¹ / 2 - (q.totient : ℝ)⁻¹ / 3 -
      (7 / 64 : ℝ) * ((q.totient : ℝ)⁻¹ / 1)) := by
    have h : 0 < (q.totient : ℝ)⁻¹ := by
      apply inv_pos.mpr; exact_mod_cast Nat.totient_pos.mpr (NeZero.pos _)
    linarith
  have hw := ((hq.sub hp).sub (hr.const_mul (7 / 64 : ℝ))).eventually_const_lt hpos
  filter_upwards [hw, (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)] with t h ht
  change 0 < t at ht
  by_contra! hn
  let u := ps a (1 + 1 * t)
  let v := ps a (1 + 2 * t)
  let w := ps a (1 + 3 * t)
  have hu : Summable u := sum_ps a (by linarith)
  have hv : Summable v := sum_ps a (by linarith)
  have hw : Summable w := sum_ps a (by linarith)
  have hterm (n : ℕ) : v n - w n - (7 / 64 : ℝ) * u n ≤ 0 := by
    by_cases hp : n.Prime
    · by_cases hh : (n : ZMod q) = a
      · let z := (n : ℝ) ^ (-t)
        have zn : 0 < (n:ℝ) := by exact_mod_cast hp.pos
        have hz : 0 ≤ z := (Real.rpow_pos_of_pos zn _).le
        have hp' (k : ℕ) : ps a (1 + (k:ℝ)*t) n = residueClass a n / n * z^k := by
          simp only [ps, hp, if_true, z]
          rw [Real.rpow_add zn, Real.rpow_one, ← Real.rpow_natCast,
            ← Real.rpow_mul zn.le, neg_mul, mul_comm t, Real.rpow_neg zn.le]
          ring
        change ps a _ n - ps a _ n - 7/64 * ps a _ n ≤ 0
        rw [show (1 + 2*t) = 1 + ((2:ℕ):ℝ)*t by norm_num, hp' 2,
            show (1 + 3*t) = 1 + ((3:ℕ):ℝ)*t by norm_num, hp' 3,
            show (1 + 1*t) = 1 + ((1:ℕ):ℝ)*t by norm_num, hp' 1]
        have hb : z ≤ 1/8 ∨ 7/8 ≤ z := by
          rcases le_or_gt z (1/8) with H | H
          · exact Or.inl H
          · exact Or.inr (hn n hp hh H)
        have hle : (z - 1/8) * (7/8 - z) ≤ 0 := by
          rcases hb with H | H
          · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
          · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        have H := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (div_nonneg (residueClass_nonneg a n) zn.le) hz) hle
        linarith only [H]
      · simp [u, v, w, ps, hh, residueClass, Set.indicator_of_notMem]
    · simp [u, v, w, ps, hp]
  have H : (∑' n, (v n - w n - (7/64:ℝ) * u n)) ≤ 0 := tsum_nonpos hterm
  rw [((hv.sub hw).tsum_sub (hu.mul_left (7/64:ℝ))), hv.tsum_sub hw, tsum_mul_left] at H
  change 0 < t * ∑' n, v n - t * ∑' n, w n - 7 / 64 * (t * ∑' n, u n) at h
  linarith only [mul_nonpos_of_nonneg_of_nonpos ht.le H, h]

/-- Any fixed invertible class has a prime with logarithm comparable to `T` at every
sufficiently large scale `T`. -/
theorem eventually_prime_log_between (ha : IsUnit a) :
    ∀ᶠ T : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (p : ZMod q) = a ∧
      Real.log (8/7) * T < Real.log p ∧ Real.log p < Real.log 8 * T := by
  have hinv : Tendsto (fun T : ℝ ↦ T⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero, (eventually_gt_atTop 0).mono (fun _ h ↦ inv_pos.mpr h)⟩
  filter_upwards [hinv.eventually (window_moment a ha), eventually_gt_atTop 0] with T hp hT
  obtain ⟨p, hp, hpa, h1, h2⟩ := hp
  refine ⟨p, hp, hpa, ?_, ?_⟩
  all_goals
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    have l1 := Real.log_lt_log (by norm_num : 0 < (1/8 : ℝ)) h1
    have l2 := Real.log_lt_log (Real.rpow_pos_of_pos hp0 _) h2
    rw [Real.log_rpow hp0] at l1 l2
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at l1
    rw [Real.log_div (by norm_num) (by norm_num)] at l2
    try rw [Real.log_div (by norm_num) (by norm_num)]
    field_simp [hT.ne'] at l1 l2
    nlinarith

end Erdos66.PrimeWindow
namespace Erdos66.PrimeWindow
open Filter Topology

/-- Prime input to a power-window radix generator. -/
theorem eventually_radix_between {m a K H : ℕ} (hm : 0 < m) (ha : a.Coprime m)
    (hK : 0 < K) (hH : 0 < H) (pmin : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD m] ∧ pmin < p ∧
      X ≤ Real.log (K * p * H * p : ℕ) ∧ Real.log (K * p * H * p : ℕ) ≤ 64 * X := by
  let : NeZero m := ⟨hm.ne'⟩
  have hmul : Tendsto (fun X:ℝ ↦ 8*X) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  have hunit : IsUnit (a : ZMod m) := by rwa [ZMod.isUnit_iff_coprime]
  have hwindow := hmul.eventually (eventually_prime_log_between (a:ZMod m) hunit)
  filter_upwards [hwindow,eventually_gt_atTop (Real.log pmin),eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (Real.log K + Real.log H)] with X h1 hmin hX hKH
  obtain ⟨p,hp,hmod,hlo,hhi⟩ := h1
  have hlo' := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<8/7)
  norm_num1 at hlo'
  have h8 : Real.log 8 ≤ 3 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num1
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hxlo : X < Real.log p := by nlinarith [mul_nonneg hX.le (sub_nonneg.mpr hlo')]
  have hxhi : Real.log p ≤ 24*X := by nlinarith [mul_nonneg hX.le (sub_nonneg.mpr h8)]
  refine ⟨p, hp, (ZMod.natCast_eq_natCast_iff ..).mp hmod, ?_, ?_⟩
  · by_contra! H
    have hle : Real.log (p:ℝ) ≤ Real.log (pmin:ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr H)
    linarith
  · have heq : Real.log (K * p * H * p : ℕ) = Real.log K + Real.log H + 2*Real.log p := by
      push_cast
      have hpP := hp.pos
      rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      ring
    rw [heq]
    constructor <;> linarith [Real.log_natCast_nonneg K,Real.log_natCast_nonneg H]

end Erdos66.PrimeWindow