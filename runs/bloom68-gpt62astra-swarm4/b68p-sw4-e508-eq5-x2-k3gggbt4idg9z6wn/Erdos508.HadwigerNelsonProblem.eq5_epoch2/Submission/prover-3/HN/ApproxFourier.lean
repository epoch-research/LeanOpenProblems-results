import Submission.HN.SmoothingFourier
import Submission.HN.Bessel

/-! # Strong convergence after circular averaging

A bounded sequence in `L¹ ∩ L²` whose pointwise Fourier integrals vanish in the
limit has strongly vanishing circular means, provided its `L¹` and `L²` norms
are uniformly bounded. On bounded sets of frequencies use dominated convergence;
on the complement use decay of the already formalized circle multiplier.
-/
namespace HN.Approx
open MeasureTheory Real FourierTransform Smoothing Filter Metric Set
open scoped FourierTransform ENNReal Topology RealInnerProductSpace

private theorem fourier_L2 {g : Plane → ℂ} (h₁ : Integrable g) (h₂ : MemLp g 2) :
    MemLp (𝓕 g) 2 volume := (memLp_congr_ae (fourier_toLp_ae h₁ h₂)).mp (Lp.memLp _)

/-- Pointwise Fourier integrals satisfy the real-valued squared-norm Plancherel identity. -/
theorem integral_norm_sq_fourier {g : Plane → ℂ} (h₁ : Integrable g) (h₂ : MemLp g 2) :
    (∫ ξ, ‖𝓕 g ξ‖^2) = ∫ x, ‖g x‖^2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      ((continuous_fourier_integral h₁).norm.pow 2).measurable.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) (h₂.1.norm.pow 2),
    lintegral_norm_sq_fourier h₁ h₂]

/-- Low-frequency pointwise convergence plus a uniform tail estimate. This lemma is independent
of the origin of the inputs `d n`: in the local application they are cutoff differences. -/
theorem tendsto_circle_sq_of_fourier (d : ℕ → Plane → ℂ) (hm : ∀ n, Measurable (d n))
    (h₁ : ∀ n, Integrable (d n)) (hb : ∀ n x, ‖d n x‖ ≤ 1) {B : ℝ}
    (hB : ∀ n, (∫ x, ‖d n x‖) ≤ B)
    (hlim : ∀ ξ, Tendsto (fun n ↦ 𝓕 (d n) ξ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, ‖circ (d n) 1 x‖^2) atTop (𝓝 0) := by
  let q n := circ (d n) 1
  have hq₁ n : Integrable (q n) := integrable_circ (hm n) (h₁ n) 1
  have h₂ n := memLp_two_of_integrable_bounded (h₁ n) (hb n)
  have hq₂ n := memLp_two_of_integrable_bounded (hq₁ n) (norm_circ_le_one (hb n) 1)
  let P (n : ℕ) (ξ : Plane) := ‖𝓕 (d n) ξ‖ ^ 2
  let Q (n : ℕ) (ξ : Plane) := ‖𝓕 (q n) ξ‖ ^ 2
  have hPi n : Integrable (P n) := (memLp_two_iff_integrable_sq_norm
    (fourier_L2 (h₁ n) (h₂ n)).1).mp (fourier_L2 (h₁ n) (h₂ n))
  have hQi n : Integrable (Q n) := (memLp_two_iff_integrable_sq_norm
    (fourier_L2 (hq₁ n) (hq₂ n)).1).mp (fourier_L2 (hq₁ n) (hq₂ n))
  have hPB (n : ℕ) : (∫ ξ, P n ξ) ≤ B := by
    change (∫ ξ, ‖𝓕 (d n) ξ‖ ^ 2) ≤ B
    rw [integral_norm_sq_fourier (h₁ n) (h₂ n)]
    refine (integral_mono ((memLp_two_iff_integrable_sq_norm (h₂ n).1).mp (h₂ n)) (h₁ n).norm ?_).trans (hB n)
    intro x
    simpa [sq] using mul_le_of_le_one_right (norm_nonneg (d n x)) (hb n x)
  have hBn : 0 ≤ B := (integral_nonneg fun x ↦ norm_nonneg (d 0 x)).trans (hB 0)
  have hmul n ξ : Q n ξ = ‖circleSymbol 1 ξ‖^2 * P n ξ := by
    simp [Q, q, P, fourier_circ (hm n) (h₁ n), mul_pow]
  have hsmall (T : ℝ) : Tendsto (fun n ↦ ∫ ξ in closedBall (0 : Plane) T, Q n ξ) atTop (𝓝 0) := by
    have H (ξ : Plane) : Tendsto (fun n ↦ Q n ξ) atTop (𝓝 0) := by
      simp only [hmul, P]
      simpa using (((hlim ξ).norm.pow 2).const_mul (‖circleSymbol 1 ξ‖^2))
    have hbd (n : ℕ) (ξ : Plane) : ‖Q n ξ‖ ≤ B ^ 2 := by
      have hf : ‖𝓕 (d n) ξ‖ ≤ B :=
        (VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞 volume (innerₗ Plane) (d n) ξ).trans (hB n)
      rw [Real.norm_of_nonneg (show 0 ≤ Q n ξ from sq_nonneg _), hmul]
      calc
        _ ≤ 1^2 * B^2 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_circleSymbol_le_one 1 ξ) 2)
          (pow_le_pow_left₀ (norm_nonneg _) hf 2) (sq_nonneg _) (by positivity)
        _ = _ := by ring
    simpa using tendsto_integral_of_dominated_convergence (μ := volume.restrict (closedBall (0:Plane) T))
      (fun _ ↦ B^2) (fun n ↦ (hQi n).aestronglyMeasurable.restrict)
      (integrableOn_const measure_closedBall_lt_top.ne) (fun n ↦ .of_forall (hbd n)) (.of_forall H)
  obtain ⟨C,hC,hs⟩ := circleSymbol_bound
  have hphys n : (∫ x, ‖circ (d n) 1 x‖^2) = ∫ ξ, Q n ξ := (integral_norm_sq_fourier (hq₁ n) (hq₂ n)).symm
  simp only [hphys]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε / (2*(B+1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηB : η * B < ε / 2 := by
    calc
      _ < η * (B+1) := by gcongr; linarith
      _ = ε / 2 := by dsimp [η]; field_simp
  let T := C / η
  let S := closedBall (0:Plane) T
  have hS : MeasurableSet S := measurableSet_closedBall
  have htail (n : ℕ) : (∫ ξ in Sᶜ, Q n ξ) ≤ η * B := by
    calc
      _ ≤ ∫ ξ in Sᶜ, η * P n ξ := by
        apply setIntegral_mono_on (hQi n).integrableOn ((hPi n).const_mul η).integrableOn hS.compl
        intro ξ hξ
        have hz : T < ‖ξ‖ := by simpa [S, mem_closedBall] using hξ
        have hz' : 0 < ‖ξ‖ := (div_pos hC hη).trans hz
        rw [hmul]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        apply (le_of_mul_le_mul_left · hz')
        calc
          _ ≤ C := by simpa only [one_mul] using hs 1 zero_lt_one ξ
          _ ≤ _ := by simpa only [mul_comm] using ((div_lt_iff₀ hη).mp hz).le
      _ = η * ∫ ξ in Sᶜ, P n ξ := integral_const_mul ..
      _ ≤ η * B := mul_le_mul_of_nonneg_left ((setIntegral_le_integral (hPi n)
        (.of_forall fun _ ↦ sq_nonneg _)).trans (hPB n)) hη.le
  filter_upwards [(hsmall T).eventually_lt_const (half_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), ← integral_add_compl hS (hQi n)]
  linarith [htail n, show (∫ ξ in S, Q n ξ) < ε / 2 from hn]

end HN.Approx
