import Submission.FourierMangoldt
import Submission.FourierPole
import Submission.BandMinorant

/-! # Prime powers in intervals of any fixed relative length -/

open MeasureTheory Filter Set FourierTransform ArithmeticFunction
open scoped Topology LSeries.notation

namespace Erdos241

private noncomputable def S (u t : ℝ) : ℂ :=
  1 + (u : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ)

private lemma re_S (u t : ℝ) : (S u t).re = 1 + u := by
  simp [S, Complex.mul_re, Complex.mul_im]

private noncomputable def F (u t : ℝ) : ℂ :=
  vonMangoldt.LFunctionResidueClassAux (1 : ZMod 1) (S |u| t)

private lemma continuous_F : Continuous F.uncurry := by
  apply (vonMangoldt.continuousOn_LFunctionResidueClassAux (1 : ZMod 1)).comp_continuous
  · dsimp [S]; fun_prop
  · intro x; exact (by simp [re_S] : 1 ≤ (S |x.1| x.2).re)

private lemma F_eq {u : ℝ} (hu : 0 < u) (t : ℝ) : F u t =
    LSeries ↗vonMangoldt (S u t) - ((u : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ))⁻¹ := by
  have huniq (n : ℕ) : (n : ZMod 1) = 1 := Subsingleton.elim _ _
  have hs : 1 < (S u t).re := by simp [re_S, hu]
  rw [F, abs_of_pos hu, vonMangoldt.eqOn_LFunctionResidueClassAux (a := (1 : ZMod 1)) isUnit_one hs]
  simp [vonMangoldt.residueClass, huniq, S]; ring

private lemma freqPhase_cont (y : ℝ) : Continuous (freqPhase y) := by unfold freqPhase; fun_prop

private lemma freqPhase_char (y t : ℝ) : freqPhase y t = (𝐞 (-(t * (-y))) : ℂ) := by
  rw [freqPhase, Real.fourierChar_apply]
  congr 1
  push_cast
  ring

private theorem shifted_halfline (g : ℝ → ℂ) (hg : Integrable g) :
    Tendsto (fun y : ℝ ↦ ∫ z : ℝ in Ioi 0, g (z - y)) atTop (𝓝 (∫ z : ℝ, g z)) := by
  have he (y : ℝ) : (∫ z : ℝ in Ioi 0, g (z - y)) = ∫ z : ℝ in Ioi (-y), g z := by
    have hpre : (fun z : ℝ ↦ z - y) ⁻¹' Ioi (-y) = Ioi 0 := by
      ext z; simp
    have hm : MeasurableEmbedding (fun z : ℝ ↦ z - y) :=
      (Homeomorph.subRight y).isClosedEmbedding.measurableEmbedding
    rw [← hpre]
    exact (measurePreserving_sub_right volume y).setIntegral_preimage_emb hm g (Ioi (-y))
  simp_rw [he, ← integral_indicator measurableSet_Ioi]
  apply tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖g z‖) _ _ hg.norm
  · exact ae_of_all _ (by intro z; apply Tendsto.congr' _ tendsto_const_nhds; filter_upwards [eventually_gt_atTop (-z)] with y hy; simp [show -y < z by linarith])
  · exact Eventually.of_forall fun y ↦ hg.1.indicator measurableSet_Ioi
  · exact Eventually.of_forall fun y ↦ ae_of_all _ fun z ↦ by
      by_cases hz : -y < z <;> simp [hz]

/-- Every sufficiently late log interval of fixed positive radius contains a prime power. -/
theorem primePow_log (eta : ℝ) (heta : 0 < eta) :
    ∀ᶠ y : ℝ in atTop, ∃ n : ℕ, IsPrimePow n ∧ |Real.log n - y| < eta := by
  obtain ⟨Φ, hΦc, hΦs, hFΦ, hmass, hsign⟩ := exists_band_minorant eta heta
  have hΦ : Integrable Φ := hΦc.integrable_of_hasCompactSupport hΦs
  let R (y u : ℝ) (t : ℝ) : ℂ := freqPhase y t * Φ t * F u t
  have hR (y : ℝ) : Continuous (R y).uncurry :=
    ((freqPhase_cont y).comp continuous_snd |>.mul (hΦc.comp continuous_snd)).mul continuous_F
  have hR' (y : ℝ) : Continuous (fun u : ℝ ↦ ∫ t, R y u t) := by
    refine continuousOn_univ.mp (continuousOn_integral_of_compact_support hΦs (hR y).continuousOn ?_)
    intro u t _ ht
    simp [R, image_eq_zero_of_notMem_tsupport ht]
  have hrem : Tendsto (fun y : ℝ ↦ ∫ t, R y 0 t) atTop (𝓝 0) := by
    convert! (Real.zero_at_infty_fourier (fun t : ℝ ↦ Φ t * F 0 t)).comp
      (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact) using 1
    ext y : 1; rw [Function.comp_apply, Real.fourier_real_eq]
    simp [R, freqPhase_char, Circle.smul_def, mul_assoc]
  have hpos : ∀ᶠ y : ℝ in atTop, 0 < ((∫ t, R y 0 t) + ∫ z : ℝ in Ioi 0, 𝓕 Φ (z - y)).re :=
    (Complex.continuous_re.tendsto _ |>.comp (hrem.add (shifted_halfline _ hFΦ))).eventually
      (lt_mem_nhds (by simpa only [zero_add] using hmass))
  filter_upwards [hpos] with y hy
  by_contra! hn
  have hnonpos (u : ℝ) (hu : 0 < u) : (∫ t, mangoldtFourierIntegrand Φ y u t).re ≤ 0 :=
    mangoldt_fourier_nonpos_of _ hΦ y u hu (fun n hn' ↦ hsign _ (hn n hn'))
  have hconv : Tendsto (fun u : ℝ ↦ ∫ t, mangoldtFourierIntegrand Φ y u t) (𝓝[>] 0)
      (𝓝 ((∫ t, R y 0 t) + ∫ z : ℝ in Ioi 0, 𝓕 Φ (z - y))) := by
    apply Tendsto.congr' _ (((hR' y).continuousAt.continuousWithinAt.tendsto).add (pole_tendsto _ hFΦ y))
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    rw [← fourier_pole Φ hΦ y u hu]
    have hP (t : ℝ) : (u : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ) ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      simp [Complex.mul_re, Complex.mul_im, ne_of_gt hu] at h'
    rw [← integral_add]
    · apply integral_congr_ae
      filter_upwards with t
      simp only [R, F_eq hu, mangoldtFourierIntegrand, freqPhase, S]
      ring
    · exact ((hR y).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (hΦs.mul_left.mul_right)
    · refine Continuous.integrable_of_hasCompactSupport ?_ (hΦs.mul_left.mul_right)
      apply Continuous.mul ((freqPhase_cont y).mul hΦc)
      exact Continuous.inv₀ (by fun_prop) hP
  exact hy.not_ge (le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hconv)
    (by filter_upwards [self_mem_nhdsWithin] with u hu; exact hnonpos u hu))

/-- Every sufficiently large multiplicative interval `(c X, X)` contains a prime power. -/
theorem primePow_interval (c : ℝ) (h0 : 0 < c) (h1 : c < 1) :
    ∀ᶠ X : ℝ in atTop, ∃ n : ℕ, IsPrimePow n ∧ c * X < n ∧ (n : ℝ) < X := by
  let eta := -Real.log c / 2
  have heta : 0 < eta := by dsimp [eta]; linarith [Real.log_neg h0 h1]
  have ht : Tendsto (fun X : ℝ ↦ Real.log X - eta) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-eta) Real.tendsto_log_atTop
  filter_upwards [ht.eventually (primePow_log eta heta), eventually_gt_atTop (0 : ℝ)] with X hX hX0
  obtain ⟨n, hn, hlog⟩ := hX
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn.pos
  rw [abs_lt] at hlog
  refine ⟨n, hn, ?_, ?_⟩
  · apply (Real.log_lt_log_iff (mul_pos h0 hX0) hn0).mp
    rw [Real.log_mul h0.ne' hX0.ne']; dsimp [eta] at hlog
    linarith
  · apply (Real.log_lt_log_iff hn0 hX0).mp; linarith

end Erdos241
