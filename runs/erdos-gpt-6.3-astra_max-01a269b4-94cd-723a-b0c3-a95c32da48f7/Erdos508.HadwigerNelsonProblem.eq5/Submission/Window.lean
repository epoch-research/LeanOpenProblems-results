import Submission.Model

/-!
# Spectrum of a finite window

Averaging the squared character sums of each color class gives a nonnegative
trigonometric polynomial on `X`. Its Haar coefficients are the correlations
of the model, weighted by the overlap of the window with its translates.
-/

open MeasureTheory
open scoped ComplexConjugate ComplexOrder NNReal ENNReal
noncomputable section
namespace HN.Harm

/-- At every nonzero frequency there is a character that flips the sign of
its evaluation. Translation by that character preserves Haar measure. -/
private lemma haar_ev (ν : Measure X) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (z : A) : (∫ χ, ev z χ ∂ν) = if z = 0 then 1 else 0 := by
  by_cases hz : z = 0
  · simp [hz]
  rw [if_neg hz]
  let ψ : X := ⟨fun t => Circle.exp (Real.pi * ((t / z : A) : ℂ).re),
    by simp, by intros; simp [add_div, mul_add]⟩
  have hψ : ev z ψ = -1 := by
    change (Circle.exp (Real.pi * ((z / z : A) : ℂ).re) : ℂ) = -1
    rw [div_self hz]
    simp [Complex.exp_pi_mul_I]
  apply integral_eq_zero_of_mul_left_eq_neg (g := ψ)
  intro χ
  rw [ev_mul, hψ, neg_one_mul]

private lemma integral_pairSum {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    (P : Finset A) {F : A → A → Ω → ℂ} (hF : ∀ b a, Integrable (F b a) ν) :
    (∫ ω, ∑ b ∈ P, ∑ a ∈ P, F b a ω ∂ν) = ∑ b ∈ P, ∑ a ∈ P, ∫ ω, F b a ω ∂ν := by
  rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun a _ => hF b a]
  exact Finset.sum_congr rfl fun b _ => integral_finsetSum _ fun a _ => hF b a

private def windowKernel (P : Finset A) (f : A → ℝ) (χ : X) : ℂ :=
  (P.card : ℂ)⁻¹ * ∑ b ∈ P, ∑ a ∈ P, (f (a-b) : ℂ) * ev (b-a) χ

/-- Orthogonality leaves only pairs `a = b + z`. -/
private lemma integral_windowKernel (ν : Measure X) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] (P : Finset A) (f : A → ℝ) (z : A) :
    (∫ χ, windowKernel P f χ * ev z χ ∂ν) = (↑(overlap P z * f z) : ℂ) := by
  have hi (b a : A) : Integrable (fun χ => (f (a-b) : ℂ) * ev (b-a+z) χ) ν :=
    (integrable_ev _ ν).const_mul _
  simp only [windowKernel, mul_assoc, Finset.sum_mul, ← ev_add]
  rw [integral_const_mul, integral_pairSum P hi]
  simp_rw [integral_const_mul, haar_ev, sub_add_eq_add_sub, sub_eq_zero, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, add_sub_cancel_left]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, overlap]
  push_cast
  ring

/-- For a fixed coloring the double sum is a sum of squares, one per color. -/
private lemma same_sum_nonneg (P : Finset A) (χ : X) (c : Config) :
    0 ≤ ∑ b ∈ P, ∑ a ∈ P, (same a b c : ℂ) * ev (b-a) χ := by
  let u (i : Fin 5) (a : A) : ℂ := if c a = i then ev a χ else 0
  have pair (b a : A) : (same a b c : ℂ) * ev (b-a) χ =
      ∑ i : Fin 5, u i b * conj (u i a) := by
    rw [Finset.sum_eq_single (c b)]
    · by_cases he : c a = c b <;> simp [u, same, he, ev_sub]
    · intro i _ hi
      simp [u, hi.symm]
    · simp
  simp_rw [pair, Finset.sum_comm (s := P) (t := (Finset.univ : Finset (Fin 5)))]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [← Finset.sum_mul_sum, ← map_sum]
  exact mul_star_self_nonneg _

private lemma windowKernel_nonneg {σ : Measure Config} [IsProbabilityMeasure σ] {f : A → ℝ}
    (h : Model σ f) (P : Finset A) (χ : X) : 0 ≤ windowKernel P f χ := by
  have hi (b a : A) : Integrable (fun c => (same a b c : ℂ) * ev (b-a) χ) σ :=
    ((integrable_same σ a b).ofReal (𝕜 := ℂ)).mul_const _
  unfold windowKernel
  refine mul_nonneg (by positivity) ?_
  calc
    0 ≤ ∫ c, ∑ b ∈ P, ∑ a ∈ P, (same a b c : ℂ) * ev (b-a) χ ∂σ :=
      integral_nonneg fun c => same_sum_nonneg P χ c
    _ = _ := by
      rw [integral_pairSum P hi]
      simp_rw [integral_mul_const, integral_complex_ofReal, h.gram]

/-- The correlations weighted by a finite nonempty window are the character
moments of a probability measure. -/
theorem window_spectrum {σ : Measure Config} [IsProbabilityMeasure σ] {f : A → ℝ}
    (h : Model σ f) (P : Finset A) (hP : P.Nonempty) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ z : A,
      (∫ χ, ev z χ ∂μ) = (↑(overlap P z * f z) : ℂ) := by
  let ν := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts X)
  have : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  let μ := ν.withDensity (fun χ => (‖windowKernel P f χ‖₊ : ℝ≥0∞))
  have hm (z : A) : (∫ χ, ev z χ ∂μ) = (↑(overlap P z * f z) : ℂ) := by
    have hc : Continuous (windowKernel P f) := by unfold windowKernel; fun_prop
    unfold μ
    rw [integral_withDensity_eq_integral_smul hc.nnnorm.measurable]
    refine Eq.trans ?_ (integral_windowKernel ν P f z)
    refine integral_congr_ae (.of_forall fun χ => ?_)
    simp only [NNReal.smul_def, Complex.real_smul, coe_nnnorm,
      Complex.norm_of_nonneg' (windowKernel_nonneg h P χ)]
  refine ⟨μ, ?_, hm⟩
  rw [isProbabilityMeasure_iff_real]
  have hcard : (P.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hP).ne'
  simpa [integral_const, Complex.real_smul, overlap, h.zero, div_self hcard] using hm 0

end HN.Harm
