import FormalConjecturesUtil

/-!
# The prime Dirichlet series and its Schwartz smoothing

The prime part of the von Mangoldt series has principal part `1 / (s - 1)`.
The contribution of the remaining prime powers converges absolutely even at
real part one, so subtracting it preserves continuity on the closed half-plane.
-/

open ArithmeticFunction ArithmeticFunction.vonMangoldt
open FourierTransform MeasureTheory SchwartzMap
open scoped Real

namespace GapSeries

noncomputable section

/-- The von Mangoldt coefficient restricted to primes. -/
def c (n : ℕ) : ℝ := if n.Prime then vonMangoldt n else 0

lemma c_nonneg (n : ℕ) : 0 ≤ c n := by
  unfold c
  split <;> simp [vonMangoldt_nonneg]

private def rest (n : ℕ) : ℝ := if n.Prime then 0 else vonMangoldt n

private lemma rest_nonneg (n : ℕ) : 0 ≤ rest n := by
  unfold rest
  split <;> simp [vonMangoldt_nonneg]

private lemma residue_one (n : ℕ) : residueClass (1 : ZMod 1) n = vonMangoldt n :=
  Set.indicator_of_mem (show n ∈ {m : ℕ | (m : ZMod 1) = 1} from Subsingleton.elim _ _) _

private lemma norm_term_real (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (h₀ : f 0 = 0)
    (s : ℂ) (n : ℕ) :
    ‖LSeries.term (fun m ↦ (f m : ℂ)) s n‖ = f n / (n : ℝ) ^ s.re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [h₀]
  · rw [LSeries.norm_term_eq]
    simp [hn, abs_of_nonneg (hf n)]

private lemma summable_rest_one : LSeriesSummable (fun n ↦ (rest n : ℂ)) 1 := by
  apply Summable.of_norm
  simp_rw [norm_term_real rest rest_nonneg (by simp [rest]), Complex.one_re, Real.rpow_one]
  simpa only [rest, residue_one] using summable_residueClass_non_primes_div (1 : ZMod 1)

private lemma continuousOn_rest :
    ContinuousOn (LSeries (fun n ↦ (rest n : ℂ))) {s | 1 ≤ s.re} := by
  refine continuousOn_tsum (f := fun n s ↦ LSeries.term (fun m ↦ (rest m : ℂ)) s n)
    (fun n ↦ ?_) (summable_norm_iff.mpr summable_rest_one) (fun n s hs ↦ ?_)
  · rcases eq_or_ne n 0 with rfl | hn
    · simpa only [LSeries.term_zero] using
        (continuousOn_const : ContinuousOn (fun _ : ℂ ↦ (0 : ℂ)) _)
    · simp only [LSeries.term_of_ne_zero hn, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
        div_eq_mul_inv, ← Complex.exp_neg]
      fun_prop
  · exact LSeries.norm_term_le_of_re_le_re _ (show (1 : ℂ).re ≤ s.re from hs) n

/-- The continuous remainder after removing the pole from the prime Dirichlet series. -/
def H (s : ℂ) : ℂ := LFunctionResidueClassAux (1 : ZMod 1) s - LSeries (fun n ↦ (rest n : ℂ)) s

theorem continuousOn_H : ContinuousOn H {s | 1 ≤ s.re} :=
  (continuousOn_LFunctionResidueClassAux (1 : ZMod 1)).sub continuousOn_rest

private lemma c_eq_sub : (fun n ↦ (c n : ℂ)) =
    (fun n ↦ (vonMangoldt n : ℂ)) - (fun n ↦ (rest n : ℂ)) := by
  funext n
  by_cases hp : n.Prime <;> simp [c, rest, hp]

/-- Absolute convergence of the prime series in the open right half-plane. -/
theorem LSeriesSummable_c {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (fun n ↦ (c n : ℂ)) s := by
  rw [c_eq_sub]
  exact (LSeriesSummable_vonMangoldt hs).sub (summable_rest_one.of_re_le_re hs.le)

/-- On the open right half-plane the pole and `H` recover the prime series. -/
theorem LSeries_c_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (c n : ℂ)) s = H s + 1 / (s - 1) := by
  have h : LFunctionResidueClassAux (1 : ZMod 1) s =
      LSeries (fun n ↦ (vonMangoldt n : ℂ)) s - 1 / (s - 1) := by
    simpa only [residue_one, Nat.totient_one, Nat.cast_one, inv_one] using
      (eqOn_LFunctionResidueClassAux (a := (1 : ZMod 1)) isUnit_one (show 1 < s.re from hs))
  rw [c_eq_sub, LSeries_sub (LSeriesSummable_vonMangoldt hs) (summable_rest_one.of_re_le_re hs.le),
    H, h]
  abel

/-- Real nonnegative weights of the absolutely convergent prime series. -/
theorem summable_weights {x : ℝ} (hx : 1 < x) :
    Summable fun n : ℕ ↦ c n / (n : ℝ) ^ x := by
  have h := summable_norm_iff.mpr (LSeriesSummable_c (s := (x : ℂ)) hx)
  simpa only [norm_term_real c c_nonneg (by simp [c]), Complex.ofReal_re] using h

private def phase (t y : ℝ) : ℂ := Complex.exp (↑(-2 * π * t * y) * Complex.I)

private lemma norm_phase (t y : ℝ) : ‖phase t y‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma phase_sub (t y u : ℝ) :
    phase t (y - u) = Complex.exp (2 * π * Complex.I * t * u) * phase t y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma integral_phase (g : 𝓢(ℝ, ℂ)) (y : ℝ) :
    (∫ t : ℝ, phase t y * g t) = 𝓕 g y := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  rfl

private lemma term_on_line (n : ℕ) (x t : ℝ) :
    LSeries.term (fun m ↦ (c m : ℂ)) ((x : ℂ) + 2 * π * Complex.I * t) n =
      (↑(c n / (n : ℝ) ^ x) : ℂ) * phase t (Real.log n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [c]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [LSeries.term_of_ne_zero hn, Complex.cpow_add _ _ hn', Complex.ofReal_div,
    Complex.ofReal_cpow n.cast_nonneg, Complex.ofReal_natCast, div_mul_eq_div_div,
    Complex.cpow_def_of_ne_zero hn' (2 * π * Complex.I * t), div_eq_mul_inv _ (Complex.exp _),
    ← Complex.exp_neg, ← Complex.natCast_log, phase]
  congr 2
  push_cast
  ring

/-- Smoothing on a vertical line of absolute convergence samples the Fourier transform
at `log n - u`, with nonnegative weights supported on primes. -/
theorem smoothed_hasSum (g : 𝓢(ℝ, ℂ)) (u σ : ℝ) (hσ : 0 < σ) :
    HasSum (fun n : ℕ ↦ (↑(c n / (n : ℝ) ^ (1 + σ)) : ℂ) * 𝓕 g (Real.log n - u))
      (∫ t : ℝ, Complex.exp (2 * π * Complex.I * t * u) * g t *
        (H ((1 + σ : ℝ) + 2 * π * Complex.I * t) + 1 / ((σ : ℂ) + 2 * π * Complex.I * t))) := by
  let a (n : ℕ) : ℝ := c n / (n : ℝ) ^ (1 + σ)
  let F (n : ℕ) (t : ℝ) : ℂ := (a n : ℂ) * (phase t (Real.log n - u) * g t)
  have ha (n : ℕ) : 0 ≤ a n := div_nonneg (c_nonneg n) (Real.rpow_nonneg n.cast_nonneg _)
  have hnorm (n : ℕ) (t : ℝ) : ‖F n t‖ = a n * ‖g t‖ := by
    simp only [F, norm_mul, norm_phase, one_mul, Complex.norm_real, Real.norm_of_nonneg (ha n)]
  have hint (n : ℕ) : Integrable (F n) := by
    refine (g.integrable.norm.const_mul (a n)).mono' ?_ (Filter.Eventually.of_forall fun t ↦ (hnorm n t).le)
    exact (by dsimp [F, phase]; fun_prop : Continuous (F n)).aestronglyMeasurable
  have hsum : Summable fun n ↦ ∫ t : ℝ, ‖F n t‖ := by
    simp_rw [hnorm, integral_const_mul]
    exact (summable_weights (show 1 < 1 + σ by linarith)).mul_right _
  have hfourier (n : ℕ) : (∫ t : ℝ, F n t) = (a n : ℂ) * 𝓕 g (Real.log n - u) := by
    rw [show F n = fun t ↦ (a n : ℂ) * (phase t (Real.log n - u) * g t) from rfl,
      integral_const_mul, integral_phase]
  have hpoint (t : ℝ) : (∑' n, F n t) = Complex.exp (2 * π * Complex.I * t * u) * g t *
      (H ((1 + σ : ℝ) + 2 * π * Complex.I * t) + 1 / ((σ : ℂ) + 2 * π * Complex.I * t)) := by
    let s : ℂ := (1 + σ : ℝ) + 2 * π * Complex.I * t
    have hs : 1 < s.re := by simpa [s, Complex.add_re, Complex.mul_re, Complex.mul_im] using hσ
    have hsub : s - 1 = (σ : ℂ) + 2 * π * Complex.I * t := by dsimp [s]; push_cast; ring
    rw [← hsub, ← LSeries_c_eq hs, LSeries, ← tsum_mul_left]
    apply tsum_congr
    intro n
    dsimp only [s]
    rw [term_on_line]
    dsimp only [F, a]
    rw [phase_sub]
    ring
  simpa only [hfourier, hpoint] using hasSum_integral_of_summable_integral_norm hint hsum

/-- A nonpositive real part of the Fourier transform at the shifted prime logarithms
gives a nonpositive real part of the smoothed prime series. -/
theorem smoothed_nonpos (g : 𝓢(ℝ, ℂ)) (u σ : ℝ) (hσ : 0 < σ)
    (hp : ∀ p : ℕ, p.Prime → (𝓕 g (Real.log p - u)).re ≤ 0) :
    (∫ t : ℝ, Complex.exp (2 * π * Complex.I * t * u) * g t *
      (H ((1 + σ : ℝ) + 2 * π * Complex.I * t) + 1 / ((σ : ℂ) + 2 * π * Complex.I * t))).re ≤ 0 := by
  have h := Complex.hasSum_re (smoothed_hasSum g u σ hσ)
  refine hasSum_le (g := fun _ : ℕ ↦ (0 : ℝ)) (fun n ↦ ?_) h hasSum_zero
  rw [Complex.re_ofReal_mul]
  by_cases hn : n.Prime
  · exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (c_nonneg n) (Real.rpow_nonneg n.cast_nonneg _))
      (hp n hn)
  · simp [c, hn]

end

end GapSeries
