import Submission.HNSix.MomentJets
import Submission.HNSix.MomentLabels

/-! # Abstract analytic TRACE obstruction

`abstract_trace` assumes the function-level root/weight and scalar root moment
data, the specified Blaschke boundary formula, and two Borel soft labels. It
deduces a.e. constancy for **both** labels. `no_open_plateau` rules out even
a plateau holding only a.e. on a nonempty open set.

To use the Borel/Haar instances on multiplicative `Circle` outside this
namespace, write `open scoped HNSix.MomentTrace`. -/

namespace HNSix.MomentTrace
open MeasureTheory Set PowerSeries
open scoped ENNReal

/-- Equality of the natural weighted moments of two nonnegative real densities
implies equality of the densities almost everywhere. -/
theorem ae_eq_of_weighted_moments {A C : Circle → ℝ} (hA : Measurable A) (hC : Measurable C)
    (hAi : Integrable A) (hCi : Integrable C) (hAp : ∀ᵐ u, 0 ≤ A u) (hCp : ∀ᵐ u, 0 ≤ C u)
    (h : ∀ n, moment A id n = moment C id n) : A =ᵐ[volume] C := by
  let μ (f : Circle → ℝ) := volume.withDensity fun u => ENNReal.ofReal (f u)
  have : IsFiniteMeasure (μ A) := isFiniteMeasure_withDensity_ofReal hAi.hasFiniteIntegral
  have : IsFiniteMeasure (μ C) := isFiniteMeasure_withDensity_ofReal hCi.hasFiniteIntegral
  have he (f : Circle → ℝ) (hm : Measurable f) (hn : ∀ᵐ u, 0 ≤ f u) (n : ℕ) :
      (∫ u : Circle, (u : ℂ)^n ∂μ f) = moment f id n := by
    dsimp only [μ]
    rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [hn] with u hu using by simp only [ENNReal.toReal_ofReal hu, Complex.real_smul, id_eq]
  have heq : μ A = μ C := measure_ext_moments fun n => by rw [he A hA hAp, he C hC hCp, h n]
  have hd := (withDensity_eq_iff_of_sigmaFinite hA.ennreal_ofReal.aemeasurable hC.ennreal_ofReal.aemeasurable).mp heq
  filter_upwards [hd, hAp, hCp] with u hu h₁ h₂ using (ENNReal.ofReal_eq_ofReal_iff h₁ h₂).mp hu

/-- A real soft label with no nonconstant natural moments is a.e. equal to its half-mean. -/
theorem SoftLabel.ae_half_of_moments {A : Circle → ℝ} (hA : SoftLabel A)
    (hz : ∀ n, 0 < n → moment A id n = 0) : A =ᵐ[volume] fun _ => 1/2 := by
  apply ae_eq_of_weighted_moments hA.measurable measurable_const hA.integrable (integrable_const _)
    (hA.bounds.mono fun _ hu => hu.1) (.of_forall fun _ => by norm_num)
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [moment, pow_zero, mul_one]
    calc
      (∫ u, (A u : ℂ)) = ((∫ u, A u : ℝ) : ℂ) := integral_ofReal
      _ = _ := by rw [hA.half_mean]; simp
  · rw [hz _ hn]; simp [moment, integral_const_mul, integral_circle_pow hn.ne']

/-- **Abstract trace theorem.** No analytic input about `B` or marginal
integrals is assumed. Even the root permutation condition is unnecessary:
continuity, the weight data, and the scalar root moment identities suffice.
The inequalities, bounds and rotation laws on the Borel labels need only hold a.e. -/
theorem abstract_trace {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1)
    {r : Circle → Fin 3 → Circle} {s : Circle → ℝ} {B : Circle → Circle}
    (H : RootWeights r s) (hB : Continuous B)
    (hval : ∀ u : Circle, (B u : ℂ) = (u : ℂ)^2 * (u-d) / (1-d*u))
    (hm : RootMoments r s B (X^2*rationalTail d))
    {A D : Circle → ℝ} (hA : SoftLabel A) (hD : SoftLabel D)
    (hoff : ∀ᵐ u, ∀ i j, i ≠ j → A (r u i) ≤ D (r u j)) :
    (A =ᵐ[volume] fun _ => 1/2) ∧ (D =ᵐ[volume] fun _ => 1/2) := by
  have hstat := H.rootLaw_eq_volume hB (fun _ hk => integral_B_pow hd₀ hd₁ hval hk) hm
  have hc := ae_fiber_labels H hstat hA hD hoff
  have hrel := moment_relation H hstat hB hm hA.integrable (hc.mono fun _ hu i => (hu i).1)
  have h₀ : constantCoeff (rationalTail d) ≠ 0 := by
    rw [(tail_jets d).1, neg_ne_zero]; exact_mod_cast hd₀.ne'
  have h₁ : coeff 1 (rationalTail d) ≠ 0 := by
    rw [(tail_jets d).2]
    have he : 1-d^2 ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr hd₁) (show 0 < 1+d by linarith)]
    exact_mod_cast he
  have elim := triangular_elimination _ _ _ h₀ h₁ hrel (fun _ hn => hA.moment_eq_zero hn)
  have ha := hA.ae_half_of_moments elim.2
  refine ⟨ha, ?_⟩
  filter_upwards [hc, ha] with u hu h
  simpa [H.root_zero] using (hu 0).2.trans h

/-- Full support of Haar excludes even an a.e. plateau of value one on a
nonempty open set. A pointwise plateau gives `hplateau` by `ae_of_all`. -/
theorem no_open_plateau {A : Circle → ℝ} (ha : A =ᵐ[volume] fun _ => 1/2)
    {U : Set Circle} (hU : IsOpen U) (hne : U.Nonempty)
    (hplateau : ∀ᵐ u, u ∈ U → A u = 1) : False := by
  apply (hU.measure_pos volume hne).ne'
  have ho : ∀ᵐ u, u ∉ U := by
    filter_upwards [ha, hplateau] with u hu hp hmem
    have := hp hmem
    norm_num [this] at hu
  simpa using ae_iff.mp ho

#print axioms abstract_trace
#print axioms no_open_plateau
end HNSix.MomentTrace
