import Submission.Boundary
import Submission.Kernel

/-!
# Prime powers in relative intervals

Apply a weak version of the Wiener–Ikehara argument to the von Mangoldt function.
The required boundary regularity is available from the proof of Dirichlet's theorem
on primes in arithmetic progressions. No quantitative zero-free region is needed.
-/

open Filter MeasureTheory Set Real Topology
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg LSeriesSummable_vonMangoldt vonMangoldt_eq_zero_iff)
open scoped FourierTransform ComplexOrder

namespace Erdos241.LogPrimes
noncomputable section

private def coeff (n : ℕ) : ℂ := vonMangoldt n

private lemma boundary :
    ∃ H : ℂ → ℂ, ContinuousOn H {s | 1 ≤ s.re} ∧
      ∀ s : ℂ, 1 < s.re → LSeries coeff s = H s + 1 / (s - 1) := by
  refine ⟨_, vonMangoldt.continuousOn_LFunctionResidueClassAux (1 : ZMod 1), ?_⟩
  intro s hs
  have e : (fun n ↦ (vonMangoldt.residueClass (1 : ZMod 1) n : ℂ)) = coeff := by
    ext1 n
    dsimp [coeff, vonMangoldt.residueClass]
    rw [indicator_of_mem (show n ∈ {m : ℕ | (m : ZMod 1) = 1} from Subsingleton.elim _ _)]
  rw [vonMangoldt.eqOn_LFunctionResidueClassAux isUnit_one hs, e]
  simp

private lemma expand_term (n : ℕ) (T η x t : ℝ) (k : ℝ → ℂ) :
    LSeries.term coeff (line T η t) n * modulate k x t =
    LSeries.term coeff ((1 + T * η : ℝ) : ℂ) n * modulate k (x - T * log n) t := by
  by_cases hn : n = 0
  · simp [hn]
  have hz : coeff 0 = 0 := by simp [coeff]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have he : Complex.log n = (log n : ℂ) := by
    rw [Complex.ofReal_log n.cast_nonneg, Complex.ofReal_natCast]
  simp only [LSeries.term_def₀ hz, Complex.cpow_def_of_ne_zero hn', he, modulate, wave, line,
    den, mul_assoc]
  rw [← mul_assoc (Complex.exp _), ← mul_assoc (Complex.exp _), ← Complex.exp_add,
    ← Complex.exp_add]
  push_cast
  congr 3
  ring

private lemma series {k : ℝ → ℂ} (hk : Continuous k) (hc : HasCompactSupport k)
    {T η : ℝ} (hT : 0 < T) (hη : 0 < η) (x : ℝ) :
    HasSum (fun n : ℕ ↦ LSeries.term coeff ((1 + T * η : ℝ) : ℂ) n *
      𝓕 k (T * log n - x)) (sample (LSeries coeff) k T η x) := by
  let c := LSeries.term coeff ((1 + T * η : ℝ) : ℂ)
  have hs : Summable c := LSeriesSummable_vonMangoldt (s := ((1 + T * η : ℝ) : ℂ))
    (by simp [mul_pos hT hη])
  let F (n : ℕ) (t : ℝ) := c n * modulate k (x - T * log n) t
  have hi : ∀ n, Integrable (F n) := fun n ↦
    ((continuous_modulate hk _).integrable_of_hasCompactSupport (compact_modulate hc _)).const_mul _
  have hm : Summable (fun n ↦ ∫ t, ‖F n t‖) := by
    simp only [F, modulate, norm_mul, norm_wave, one_mul, integral_const_mul]
    exact hs.norm.mul_right _
  have he (n : ℕ) : (∫ t, F n t) = c n * 𝓕 k (T * log n - x) := by
    have hw := fourier_modulate k (x - T * log n) 0
    rw [Real.fourier_real_eq_integral_exp_smul, zero_sub, neg_sub] at hw
    simp only [F, integral_const_mul]
    congr 1
    simpa using hw
  have he' (t : ℝ) : (∑' n, F n t) = LSeries coeff (line T η t) * modulate k x t := by
    rw [LSeries, ← tsum_mul_right]
    exact tsum_congr fun n ↦ (expand_term n T η x t k).symm
  have ha := hasSum_integral_of_summable_integral_norm hi hm
  simp_rw [he, he'] at ha
  exact ha

private lemma detect {k : ℝ → ℂ} (hk : Continuous k) (hc : HasCompactSupport k)
    {r : ℝ} (hr : ∀ y, r ≤ |y| → (𝓕 k y).re ≤ 0)
    {T η : ℝ} (hT : 0 < T) (hη : 0 < η) {x : ℝ}
    (hp : 0 < (sample (LSeries coeff) k T η x).re) :
    ∃ q : ℕ, IsPrimePow q ∧ |T * log q - x| < r := by
  by_contra! h
  have hs := series hk hc hT hη x
  rw [← hs.tsum_eq, Complex.re_tsum hs.summable] at hp
  apply hp.not_ge
  apply tsum_nonpos
  intro n
  by_cases hn : IsPrimePow n
  · have h' : 0 ≤ coeff n := Complex.nonneg_iff.mpr ⟨vonMangoldt_nonneg, rfl⟩
    have h'' := Complex.nonneg_iff.mp (LSeries.term_nonneg h' (1 + T * η))
    rw [Complex.mul_re, ← h''.2, zero_mul, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos h''.1 (hr _ (h n hn))
  · simp [LSeries.term, coeff, vonMangoldt_eq_zero_iff.mpr hn]

theorem log_approx {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in atTop, ∃ q : ℕ, IsPrimePow q ∧ |log q - x| < δ := by
  obtain ⟨k, r, hk, hc, hi, h0, hr, hkr⟩ := exists_kernel
  obtain ⟨H, hH, hW⟩ := boundary
  let T := r / δ
  have hT : 0 < T := div_pos hr hδ
  have h := eventually_sample_pos hk hc hi h0 hH hW hT
  filter_upwards [(tendsto_id.const_mul_atTop hT).eventually h] with x hx
  obtain ⟨η, hη, hx'⟩ := hx
  obtain ⟨q, hq, hqr⟩ := detect hk hc hkr hT hη hx'
  refine ⟨q, hq, (mul_lt_mul_iff_right₀ hT).mp ?_⟩
  change |T * log q - T * x| < r at hqr
  rw [← mul_sub, abs_mul, abs_of_pos hT] at hqr
  rwa [show T * δ = r from div_mul_cancel₀ r hδ.ne']

/-- For any `0 < c < 1`, every sufficiently large interval `(cX, X)` contains a prime power. -/
theorem relative_interval {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ X in atTop, ∃ q : ℕ, IsPrimePow q ∧ c * X < (q : ℝ) ∧ (q : ℝ) < X := by
  let δ := -log c / 2
  have hδ : 0 < δ := by unfold δ; linarith [Real.log_neg hc hc']
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_atTop_add_const_right _ (-δ) Real.tendsto_log_atTop).eventually (log_approx hδ)] with X hX ha
  obtain ⟨q, hq, h⟩ := ha
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  refine ⟨q, hq, ?_, ?_⟩
  · rw [← Real.log_lt_log_iff (mul_pos hc hX) hq', Real.log_mul hc.ne' hX.ne']
    linarith [show δ = -log c / 2 by rfl, (abs_sub_lt_iff.mp h).2]
  · rw [← Real.log_lt_log_iff hq' hX]
    linarith [(abs_sub_lt_iff.mp h).1]

end
end Erdos241.LogPrimes
