import Mathlib
import Submission.C4Partial

/-!
# The sharp C₄ extremal asymptotic

This file closes the unconditional C₄ development in `C4Partial`.  The only
number-theoretic input beyond elementary estimates is Mathlib's unconditional
zeta nonvanishing, encoded by the continuous boundary value of the von Mangoldt
L-series.  Fourier smoothing with a positive band-limited Schwartz kernel and
a Tauberian argument establish ψ(x)/x → 1, hence θ(x)/x → 1.  The construction
and extremal estimates in `C4Partial` then give the global equivalent.

No prime-gap or prime-number-theorem hypothesis is assumed.
-/

section C4PrimeBoundarySection

/-
An unconditional analytic input for the C₄ investigation: the von Mangoldt
L-series has a continuous remainder after subtracting its pole at 1.  This is
not the prime number theorem or a relative prime-gap theorem; a Tauberian step
is still needed to recover short intervals.
-/

open Complex Finset Filter MeasureTheory Asymptotics Topology
open scoped Chebyshev
namespace C4PrimeBoundary

noncomputable def remainder (s : ℂ) : ℂ :=
  ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (0 : ZMod 1) s

theorem remainder_continuous : ContinuousOn remainder {s : ℂ | 1 ≤ s.re} := by
  exact ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux (0 : ZMod 1)

theorem residueClass_one (n : ℕ) :
    ArithmeticFunction.vonMangoldt.residueClass (0 : ZMod 1) n =
      ArithmeticFunction.vonMangoldt n := by
  simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply,
    Set.mem_ofPred_eq]
  rw [if_pos (Subsingleton.elim (n : ZMod 1) 0)]

theorem remainder_eq (s : ℂ) (hs : 1 < s.re) :
    remainder s =
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s - 1 / (s - 1) := by
  have ha : IsUnit (0 : ZMod 1) := by
    have hh : (0 : ZMod 1) = 1 := Subsingleton.elim _ _
    rw [hh]
    exact isUnit_one
  have hh := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux ha hs
  simpa only [remainder, residueClass_one, Nat.totient_one, Nat.cast_one,
    inv_one] using hh

/-- The shifted remainder for the Laplace transform of the normalized ψ error. -/
noncomputable def laplaceBoundary (z : ℂ) : ℂ :=
  (remainder (1 + z) - 1) / (1 + z)

theorem laplaceBoundary_continuous :
    ContinuousOn laplaceBoundary {z : ℂ | 0 ≤ z.re} := by
  have hadd : Continuous (fun z : ℂ => 1 + z) := continuous_const.add continuous_id
  have hcomp : ContinuousOn (fun z : ℂ => remainder (1 + z)) {z : ℂ | 0 ≤ z.re} := by
    apply remainder_continuous.comp hadd.continuousOn
    intro z hz
    simp only [Set.mem_ofPred_eq, add_re, one_re] at hz ⊢
    linarith
  unfold laplaceBoundary
  apply ContinuousOn.div (hcomp.sub continuousOn_const) hadd.continuousOn
  intro z hz
  apply Complex.ne_zero_of_re_pos
  simp only [Set.mem_ofPred_eq] at hz
  simp only [add_re, one_re]
  linarith

theorem laplaceBoundary_eq (z : ℂ) (hz : 0 < z.re) :
    laplaceBoundary z =
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (1 + z) / (1 + z) - 1 / z := by
  have hs : 1 < (1 + z).re := by simp only [add_re, one_re]; linarith
  have hz0 : z ≠ 0 := Complex.ne_zero_of_re_pos hz
  have hs0 : 1 + z ≠ 0 := Complex.ne_zero_of_re_pos (by
    simp only [add_re, one_re]; linarith)
  rw [laplaceBoundary, remainder_eq _ hs]
  have hsub : (1 + z) - 1 = z := by ring
  rw [hsub]
  field_simp
  ring

theorem psi_eq_sum_from_one (x : ℝ) :
    Chebyshev.psi x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n := by
  rw [Chebyshev.psi]
  have hset : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [hset]

theorem psi_sum_isBigO :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k)
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
  refine IsBigO.of_bound (Real.log 4 + 4) (Eventually.of_forall fun n => ?_)
  have heq : (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k) =
      Chebyshev.psi (n : ℝ) := by
    rw [psi_eq_sum_from_one]
    simp
  rw [heq, Real.rpow_one, Real.norm_of_nonneg (Chebyshev.psi_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg n)]
  exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)

theorem vonMangoldt_integral (s : ℂ) (hs : 1 < s.re) :
    LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      s * ∫ t in Set.Ioi (1 : ℝ),
        (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have hh := LSeries_eq_mul_integral_of_nonneg ArithmeticFunction.vonMangoldt
    (r := 1) (by norm_num) hs psi_sum_isBigO
    (fun n => ArithmeticFunction.vonMangoldt_nonneg)
  convert hh using 1
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [psi_eq_sum_from_one, Complex.ofReal_sum]

end C4PrimeBoundary

end C4PrimeBoundarySection

section C4PsiLaplaceSection

/-
The bounded normalized Chebyshev-ψ error and its Laplace transform.  Combined
with Mathlib's zeta nonvanishing, this proves the boundary-continuity
hypothesis of a Wiener–Ikehara-type theorem, but does not itself prove the
Tauberian conclusion or the prime number theorem.
-/

open Complex Finset Filter MeasureTheory Asymptotics Topology
open scoped Chebyshev
namespace C4PsiLaplace

noncomputable def psiLogError (t : ℝ) : ℂ :=
  (Chebyshev.psi (Real.exp t) / Real.exp t - 1 : ℝ)

theorem psiLogError_measurable : Measurable psiLogError := by
  unfold psiLogError
  have hp : Measurable (fun t : ℝ => Chebyshev.psi (Real.exp t)) :=
    Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable
  exact Complex.continuous_ofReal.measurable.comp
    ((hp.div Real.continuous_exp.measurable).sub measurable_const)

theorem psiLogError_bound (t : ℝ) : ‖psiLogError t‖ ≤ Real.log 4 + 5 := by
  have he : 0 < Real.exp t := Real.exp_pos _
  have hp : 0 ≤ Chebyshev.psi (Real.exp t) / Real.exp t :=
    div_nonneg (Chebyshev.psi_nonneg _) he.le
  have hu : Chebyshev.psi (Real.exp t) / Real.exp t ≤ Real.log 4 + 4 :=
    (div_le_iff₀ he).2 (Chebyshev.psi_le_const_mul_self he.le)
  have hl : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [psiLogError, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem psiError_exp_integrable (z : ℂ) (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => psiLogError t * Complex.exp (-z * (t : ℂ))) (Set.Ioi 0) := by
  have hbase : IntegrableOn (fun t : ℝ => Real.exp (-z.re * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  apply (hbase.const_mul (Real.log 4 + 5)).mono'
  · exact (psiLogError_measurable.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_exp]
    simp only [neg_re, ofReal_re, ofReal_im, mul_re, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right (psiLogError_bound t) (Real.exp_nonneg _)

theorem psi_integral_log (s : ℂ) (hs : 1 < s.re) :
    LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s / s =
      ∫ t in Set.Ioi (0 : ℝ),
        (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-s * (t : ℂ)) := by
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
  have hi := integral_comp_exp_Ioi
    (fun x : ℝ => (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-(s + 1))) 0
  rw [Real.exp_zero] at hi
  calc
    _ = ∫ x in Set.Ioi (1 : ℝ),
        (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
      rw [C4PrimeBoundary.vonMangoldt_integral s hs]
      field_simp
    _ = ∫ t in Set.Ioi (0 : ℝ),
        Real.exp t • ((Chebyshev.psi (Real.exp t) : ℂ) *
          (Real.exp t : ℂ) ^ (-(s + 1))) := hi.symm
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      have he : (Real.exp t : ℂ) ≠ 0 := by
        exact_mod_cast (Real.exp_ne_zero t)
      rw [Complex.real_smul, Complex.cpow_def_of_ne_zero he,
        ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp, Complex.ofReal_exp]
      have heq : Complex.exp (t : ℂ) * Complex.exp ((t : ℂ) * (-(s + 1))) =
          Complex.exp (-s * (t : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      rw [← heq]
      ring

theorem psiError_pointwise (z : ℂ) (t : ℝ) :
    psiLogError t * Complex.exp (-z * (t : ℂ)) =
      (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-(1 + z) * (t : ℂ)) -
        Complex.exp (-z * (t : ℂ)) := by
  unfold psiLogError
  rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, div_eq_mul_inv]
  have heq : (Real.exp t : ℂ)⁻¹ * Complex.exp (-z * (t : ℂ)) =
      Complex.exp (-(1 + z) * (t : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    ring
  calc
    _ = (Chebyshev.psi (Real.exp t) : ℂ) *
        ((Real.exp t : ℂ)⁻¹ * Complex.exp (-z * (t : ℂ))) -
        Complex.exp (-z * (t : ℂ)) := by ring
    _ = _ := by rw [heq]

theorem laplaceBoundary_integral (z : ℂ) (hz : 0 < z.re) :
    C4PrimeBoundary.laplaceBoundary z =
      ∫ t in Set.Ioi (0 : ℝ), psiLogError t * Complex.exp (-z * (t : ℂ)) := by
  have hE : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ))) (Set.Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (by simpa using hz) 0
  have hG := psiError_exp_integrable z hz
  have hM : IntegrableOn (fun t : ℝ =>
      (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-(1 + z) * (t : ℂ))) (Set.Ioi 0) := by
    have hh := hG.add hE
    apply hh.congr
    filter_upwards [] with t
    change psiLogError t * Complex.exp (-z * (t : ℂ)) + Complex.exp (-z * (t : ℂ)) = _
    rw [psiError_pointwise]
    ring
  have hInt : (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ))) = 1 / z := by
    have hh := integral_exp_mul_complex_Ioi (a := -z) (by simpa using hz) 0
    simpa using hh
  have hs : 1 < (1 + z).re := by simp only [add_re, one_re]; linarith
  rw [C4PrimeBoundary.laplaceBoundary_eq z hz, psi_integral_log (1 + z) hs, ← hInt,
    ← integral_sub hM hE]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact (psiError_pointwise z t).symm

end C4PsiLaplace

end C4PsiLaplaceSection

section C4FourierBoundarySection

/-
The Fourier transform of a damped normalized ψ-error is the boundary-regular
Laplace transform supplied by zeta nonvanishing.  No Tauberian conclusion is
assumed or asserted here.
-/

open MeasureTheory Filter Topology Complex
open scoped FourierTransform RealInnerProductSpace Convolution SchwartzMap
namespace C4FourierBoundary

noncomputable def damped (a : ℝ) : ℝ → ℂ :=
  (Set.Ioi (0 : ℝ)).indicator
    (fun t => C4PsiLaplace.psiLogError t * Complex.exp (-(a : ℂ) * (t : ℂ)))

theorem damped_integrable {a : ℝ} (ha : 0 < a) : Integrable (damped a) := by
  unfold damped
  apply (integrable_indicator_iff measurableSet_Ioi).2
  exact C4PsiLaplace.psiError_exp_integrable (a : ℂ) (by simpa)

theorem damped_fourier (a ξ : ℝ) (ha : 0 < a) :
    𝓕 (damped a) ξ =
      C4PrimeBoundary.laplaceBoundary ((a : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) := by
  let z : ℂ := (a : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I
  have hz : 0 < z.re := by
    dsimp [z]
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_self, add_zero]
    exact ha
  rw [C4PsiLaplace.laplaceBoundary_integral z hz]
  rw [Real.fourier_eq']
  have hfun : (fun t : ℝ => Complex.exp ((↑(-2 * Real.pi * ⟪t, ξ⟫) * Complex.I)) •
      damped a t) = (Set.Ioi (0 : ℝ)).indicator
        (fun t => C4PsiLaplace.psiLogError t * Complex.exp (-z * (t : ℂ))) := by
    funext t
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem ht]
      simp only [damped, Set.indicator_of_mem ht, smul_eq_mul, Real.inner_apply]
      have he : Complex.exp ((↑(-2 * Real.pi * (t * ξ)) * Complex.I)) *
          Complex.exp (-(a : ℂ) * (t : ℂ)) = Complex.exp (-z * (t : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        dsimp [z]
        push_cast
        ring
      calc
        _ = C4PsiLaplace.psiLogError t *
            (Complex.exp ((↑(-2 * Real.pi * (t * ξ)) * Complex.I)) *
              Complex.exp (-(a : ℂ) * (t : ℂ))) := by ring
        _ = _ := by rw [he]
    · rw [Set.indicator_of_notMem ht]
      simp [damped, ht]
  rw [hfun, integral_indicator measurableSet_Ioi]

noncomputable def multiplier (a : ℝ) (H : SchwartzMap ℝ ℂ) (ξ : ℝ) : ℂ :=
  C4PrimeBoundary.laplaceBoundary ((a : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) * H ξ

theorem multiplier_continuous (a : ℝ) (ha : 0 ≤ a) (H : SchwartzMap ℝ ℂ) :
    Continuous (multiplier a H) := by
  let path : ℝ → ℂ := fun ξ => (a : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I
  have hp : Continuous path := by dsimp [path]; fun_prop
  have hmaps : Set.MapsTo path Set.univ {z : ℂ | 0 ≤ z.re} := by
    intro ξ hξ
    change 0 ≤ (path ξ).re
    dsimp [path]
    simpa using ha
  have hc := C4PrimeBoundary.laplaceBoundary_continuous.comp hp.continuousOn hmaps
  have hc' : Continuous (fun ξ => C4PrimeBoundary.laplaceBoundary (path ξ)) :=
    continuousOn_univ.1 hc
  exact hc'.mul H.continuous

theorem multiplier_integrable (a : ℝ) (ha : 0 ≤ a) (H : SchwartzMap ℝ ℂ)
    (hH : HasCompactSupport (H : ℝ → ℂ)) : Integrable (multiplier a H) := by
  apply (multiplier_continuous a ha H).integrable_of_hasCompactSupport
  exact hH.mul_left

/-- An exact spectral identity before removing the positive damping. -/
theorem spectral_identity (H : SchwartzMap ℝ ℂ)
    (hH : HasCompactSupport (H : ℝ → ℂ)) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), C4PsiLaplace.psiLogError t *
      Complex.exp (-(a : ℂ) * (t : ℂ)) *
        ((𝓕⁻ H : SchwartzMap ℝ ℂ) (x - t))) =
      𝓕⁻ (multiplier a H) x := by
  let K : SchwartzMap ℝ ℂ := 𝓕⁻ H
  have hf : Integrable (damped a) := damped_integrable ha
  have hg : Integrable (K : ℝ → ℂ) := K.integrable
  have hconv : Integrable ((damped a) ⋆[ContinuousLinearMap.mul ℂ ℂ] (K : ℝ → ℂ)) :=
    hf.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hg
  have hbound : BddAbove (Set.range fun x : ℝ => ‖K x‖) := by
    refine ⟨SchwartzMap.seminorm ℂ 0 0 K, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact K.norm_le_seminorm ℂ x
  have hcont : Continuous ((damped a) ⋆[ContinuousLinearMap.mul ℂ ℂ] (K : ℝ → ℂ)) :=
    hbound.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℂ ℂ) hf K.continuous
  have hfour : 𝓕 ((damped a) ⋆[ContinuousLinearMap.mul ℂ ℂ] (K : ℝ → ℂ)) =
      multiplier a H := by
    funext ξ
    rw [Real.fourier_mul_convolution_eq hf hg, damped_fourier a ξ ha]
    have hK : 𝓕 (K : ℝ → ℂ) = (H : ℝ → ℂ) := by
      rw [← SchwartzMap.fourier_coe]
      change ((𝓕 (𝓕⁻ H : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ) : ℝ → ℂ) = H
      rw [FourierInvPair.fourier_fourierInv_eq]
    rw [hK]
    rfl
  have htrans : Integrable (𝓕 ((damped a) ⋆[ContinuousLinearMap.mul ℂ ℂ] (K : ℝ → ℂ))) := by
    rw [hfour]
    exact multiplier_integrable a ha.le H hH
  have hi := hconv.fourierInv_fourier_eq htrans (hcont.continuousAt (x := x))
  rw [hfour, MeasureTheory.convolution_mul] at hi
  have hind : (fun t : ℝ => damped a t * K (x - t)) =
      (Set.Ioi (0 : ℝ)).indicator (fun t => C4PsiLaplace.psiLogError t *
        Complex.exp (-(a : ℂ) * (t : ℂ)) * K (x - t)) := by
    funext t
    simp only [damped, Set.indicator_mul_left]
  rw [hind, integral_indicator measurableSet_Ioi] at hi
  exact hi.symm

end C4FourierBoundary

end C4FourierBoundarySection

section C4SmoothedPsiSection

/-
Band-limited smoothing of the normalized Chebyshev ψ error.  The limit is an
unconditional consequence of the zeta boundary theorem and Riemann–Lebesgue.
It is not yet the pointwise Tauberian conclusion needed for relative gaps.
-/

open MeasureTheory Filter Topology Complex
open scoped FourierTransform RealInnerProductSpace Convolution SchwartzMap
namespace C4SmoothedPsi

noncomputable def dampSeq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem dampSeq_pos (n : ℕ) : 0 < dampSeq n := by
  dsimp [dampSeq]
  positivity

theorem dampSeq_le_one (n : ℕ) : dampSeq n ≤ 1 := by
  dsimp [dampSeq]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [div_le_one (by positivity)]
  linarith

theorem dampSeq_tendsto : Tendsto dampSeq atTop (𝓝 0) := by
  exact tendsto_one_div_add_atTop_nhds_zero_nat

theorem multiplier_uniform (H : SchwartzMap ℝ ℂ)
    (hH : HasCompactSupport (H : ℝ → ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ ξ : ℝ,
      ‖C4FourierBoundary.multiplier a H ξ‖ ≤ C * ‖H ξ‖ := by
  let K : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ tsupport (H : ℝ → ℂ)
  let path : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + (2 * Real.pi * p.2 : ℝ) * Complex.I
  have hK : IsCompact K := isCompact_Icc.prod hH.isCompact
  have hp : Continuous path := by dsimp [path]; fun_prop
  have hmaps : Set.MapsTo path K {z : ℂ | 0 ≤ z.re} := by
    intro p hp'
    have ha : 0 ≤ p.1 := (Set.mem_prod.mp hp').1.1
    change 0 ≤ (path p).re
    dsimp [path]
    simpa using ha
  have hc := C4PrimeBoundary.laplaceBoundary_continuous.comp hp.continuousOn hmaps
  obtain ⟨C₀, hC₀⟩ := bddAbove_def.mp (hK.bddAbove_image hc.norm)
  let C : ℝ := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  refine ⟨C, hC, ?_⟩
  intro a ha ξ
  by_cases hξ : H ξ = 0
  · simp [C4FourierBoundary.multiplier, hξ]
  · have hξ' : ξ ∈ tsupport (H : ℝ → ℂ) :=
      subset_tsupport _ (Function.mem_support.mpr hξ)
    have hp' : (a, ξ) ∈ K := Set.mem_prod.mpr ⟨ha, hξ'⟩
    have hb : ‖C4PrimeBoundary.laplaceBoundary (path (a, ξ))‖ ≤ C₀ :=
      hC₀ _ (Set.mem_image_of_mem _ hp')
    have hb' : ‖C4PrimeBoundary.laplaceBoundary (path (a, ξ))‖ ≤ C :=
      hb.trans (le_max_left _ _)
    change ‖C4PrimeBoundary.laplaceBoundary (path (a, ξ)) * H ξ‖ ≤ C * ‖H ξ‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hb' (norm_nonneg _)

theorem multiplier_tendsto (H : SchwartzMap ℝ ℂ) (ξ : ℝ) :
    Tendsto (fun n : ℕ => C4FourierBoundary.multiplier (dampSeq n) H ξ) atTop
      (𝓝 (C4FourierBoundary.multiplier 0 H ξ)) := by
  let z (a : ℝ) : ℂ := (a : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I
  have hz : Tendsto (fun n : ℕ => z (dampSeq n)) atTop (𝓝 (z 0)) := by
    have hh := (Complex.continuous_ofReal.continuousAt.tendsto.comp dampSeq_tendsto).add
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 * Real.pi * ξ : ℝ) * Complex.I)
        atTop (𝓝 ((2 * Real.pi * ξ : ℝ) * Complex.I)))
    simpa [z] using hh
  have hmem : ∀ᶠ n : ℕ in atTop, z (dampSeq n) ∈ {w : ℂ | 0 ≤ w.re} := by
    filter_upwards [] with n
    dsimp [z]
    simpa using (dampSeq_pos n).le
  have hz0 : z 0 ∈ {w : ℂ | 0 ≤ w.re} := by
    change 0 ≤ (z 0).re
    dsimp [z]
    simp
  have hb := (C4PrimeBoundary.laplaceBoundary_continuous.continuousWithinAt hz0).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hz, hmem⟩)
  have hh := hb.mul_const (H ξ)
  simpa [C4FourierBoundary.multiplier, z] using hh

/-- Remove the positive damping from the time-domain side. -/
theorem time_integral_tendsto (H : SchwartzMap ℝ ℂ) (x : ℝ) :
    Tendsto (fun n : ℕ => ∫ t in Set.Ioi (0 : ℝ),
      C4PsiLaplace.psiLogError t * Complex.exp (-(dampSeq n : ℂ) * (t : ℂ)) *
        ((𝓕⁻ H : SchwartzMap ℝ ℂ) (x - t))) atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), C4PsiLaplace.psiLogError t *
        ((𝓕⁻ H : SchwartzMap ℝ ℂ) (x - t)))) := by
  let K : SchwartzMap ℝ ℂ := 𝓕⁻ H
  let C : ℝ := Real.log 4 + 5
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound : Integrable (fun t : ℝ => C * ‖K (x - t)‖)
      (volume.restrict (Set.Ioi 0)) := by
    exact ((K.integrable.comp_sub_left x).norm.const_mul C).mono_measure Measure.restrict_le_self
  apply tendsto_integral_of_dominated_convergence (fun t => C * ‖K (x - t)‖)
  · intro n
    have h₁ := C4PsiLaplace.psiLogError_measurable
    have h₂ : Continuous (fun t : ℝ => Complex.exp (-(dampSeq n : ℂ) * (t : ℂ))) := by fun_prop
    have h₃ : Continuous (fun t : ℝ => K (x - t)) := K.continuous.comp (by fun_prop)
    exact ((h₁.mul h₂.measurable).mul h₃.measurable).aestronglyMeasurable
  · exact hbound
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
    have he : ‖Complex.exp (-(dampSeq n : ℂ) * (t : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
        Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (dampSeq_pos n).le) ht0
    have hg : ‖C4PsiLaplace.psiLogError t‖ ≤ C := C4PsiLaplace.psiLogError_bound t
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (C * 1) * ‖K (x - t)‖ := by gcongr
      _ = _ := by ring
  · filter_upwards [] with t
    have ha : Tendsto (fun n : ℕ => (dampSeq n : ℂ)) atTop (𝓝 0) := by
      have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp dampSeq_tendsto
      change Tendsto (fun n : ℕ => (dampSeq n : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) at hh
      simpa using hh
    have he : Tendsto (fun n : ℕ => Complex.exp (-(dampSeq n : ℂ) * (t : ℂ)))
        atTop (𝓝 1) := by
      have hh := Complex.continuous_exp.continuousAt.tendsto.comp
        (ha.neg.mul_const (t : ℂ))
      change Tendsto (fun n : ℕ => Complex.exp (-(dampSeq n : ℂ) * (t : ℂ)))
        atTop (𝓝 (Complex.exp (-(0 : ℂ) * (t : ℂ)))) at hh
      simpa using hh
    have hh := (he.const_mul (C4PsiLaplace.psiLogError t)).mul_const (K (x - t))
    simpa using hh

/-- Remove the positive damping from the frequency-domain side. -/
theorem frequency_integral_tendsto (H : SchwartzMap ℝ ℂ)
    (hH : HasCompactSupport (H : ℝ → ℂ)) (x : ℝ) :
    Tendsto (fun n : ℕ => 𝓕⁻ (C4FourierBoundary.multiplier (dampSeq n) H) x) atTop
      (𝓝 (𝓕⁻ (C4FourierBoundary.multiplier 0 H) x)) := by
  obtain ⟨C, hC, hbound⟩ := multiplier_uniform H hH
  simp_rw [Real.fourierInv_eq']
  apply tendsto_integral_of_dominated_convergence (fun ξ => C * ‖H ξ‖)
  · intro n
    have hm := C4FourierBoundary.multiplier_continuous (dampSeq n) (dampSeq_pos n).le H
    have hp : Continuous (fun ξ : ℝ => Complex.exp ((↑(2 * Real.pi * ⟪ξ, x⟫) * Complex.I))) := by
      fun_prop
    exact (hp.mul hm).aestronglyMeasurable
  · exact H.integrable.norm.const_mul C
  · intro n
    filter_upwards [] with ξ
    have ha : dampSeq n ∈ Set.Icc (0 : ℝ) 1 := ⟨(dampSeq_pos n).le, dampSeq_le_one n⟩
    have hh := hbound (dampSeq n) ha ξ
    simp only [smul_eq_mul, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self,
      Real.exp_zero, one_mul]
    exact hh
  · filter_upwards [] with ξ
    have hh := (multiplier_tendsto H ξ).const_mul
      (Complex.exp ((↑(2 * Real.pi * ⟪ξ, x⟫) * Complex.I)))
    simpa [smul_eq_mul] using hh

/-- Boundary Fourier inversion for each compactly supported smooth frequency test. -/
theorem undamped_spectral_identity (H : SchwartzMap ℝ ℂ)
    (hH : HasCompactSupport (H : ℝ → ℂ)) (x : ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), C4PsiLaplace.psiLogError t *
      ((𝓕⁻ H : SchwartzMap ℝ ℂ) (x - t))) =
      𝓕⁻ (C4FourierBoundary.multiplier 0 H) x := by
  have hl := time_integral_tendsto H x
  have hr := frequency_integral_tendsto H hH x
  apply tendsto_nhds_unique hl
  apply hr.congr'
  filter_upwards [] with n
  exact (C4FourierBoundary.spectral_identity H hH (dampSeq_pos n) x).symm

/-- All band-limited Schwartz averages of the normalized ψ-error tend to zero. -/
theorem bandlimited_psi_error_tendsto (H : SchwartzMap ℝ ℂ)
    (hH : HasCompactSupport (H : ℝ → ℂ)) :
    Tendsto (fun x : ℝ => ∫ t in Set.Ioi (0 : ℝ), C4PsiLaplace.psiLogError t *
      ((𝓕⁻ H : SchwartzMap ℝ ℂ) (x - t))) atTop (𝓝 0) := by
  have hneg : Tendsto (fun x : ℝ => -x) atTop (cocompact ℝ) :=
    tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact
  have hh := (Real.zero_at_infty_fourier (C4FourierBoundary.multiplier 0 H)).comp hneg
  change Tendsto (fun x : ℝ => 𝓕 (C4FourierBoundary.multiplier 0 H) (-x))
    atTop (𝓝 0) at hh
  have hh' : Tendsto (fun x : ℝ => 𝓕⁻ (C4FourierBoundary.multiplier 0 H) x)
      atTop (𝓝 0) := by
    simpa only [Real.fourierInv_eq_fourier_neg] using hh
  exact hh'.congr (fun x => (undamped_spectral_identity H hH x).symm)

end C4SmoothedPsi

end C4SmoothedPsiSection

section C4BandlimitedKernelSection

/- Construction of one nonnegative, integrable, band-limited Schwartz kernel.
Dilation and the pointwise Tauberian argument are separate. -/

open MeasureTheory Filter Topology Complex
open scoped FourierTransform RealInnerProductSpace Convolution SchwartzMap ContDiff
namespace C4BandlimitedKernel

noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

noncomputable def freqBumpFn (x : ℝ) : ℂ := (bump x : ℂ)

theorem freqBumpFn_compact : HasCompactSupport freqBumpFn := by
  apply bump.hasCompactSupport.mono
  intro x hx
  simp only [Function.mem_support, freqBumpFn, Complex.ofReal_ne_zero] at hx ⊢
  exact hx

theorem freqBumpFn_smooth : ContDiff ℝ ∞ freqBumpFn := by
  exact Complex.ofRealCLM.contDiff.comp bump.contDiff

noncomputable def freqBump : SchwartzMap ℝ ℂ :=
  freqBumpFn_compact.toSchwartzMap freqBumpFn_smooth

theorem freqBump_apply (x : ℝ) : freqBump x = (bump x : ℂ) := rfl

theorem freqBump_compact : HasCompactSupport (freqBump : ℝ → ℂ) := freqBumpFn_compact

theorem freqBump_even (x : ℝ) : freqBump (-x) = freqBump x := by
  simp only [freqBump_apply, bump.neg]

theorem freqBump_real (x : ℝ) : (starRingEnd ℂ) (freqBump x) = freqBump x := by
  simp [freqBump_apply]

noncomputable def squareFrequency : SchwartzMap ℝ ℂ :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) freqBump freqBump

theorem squareFrequency_compact : HasCompactSupport (squareFrequency : ℝ → ℂ) := by
  have heq : (squareFrequency : ℝ → ℂ) =
      ((freqBump : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] (freqBump : ℝ → ℂ)) := by
    funext x
    exact SchwartzMap.convolution_apply (ContinuousLinearMap.mul ℂ ℂ) freqBump freqBump x
  rw [heq]
  exact freqBump_compact.convolution (ContinuousLinearMap.mul ℂ ℂ) freqBump_compact

noncomputable def rootKernel : SchwartzMap ℝ ℂ := 𝓕⁻ freqBump
noncomputable def kernelComplex : SchwartzMap ℝ ℂ := 𝓕⁻ squareFrequency
noncomputable def kernel (x : ℝ) : ℝ := (kernelComplex x).re

theorem rootKernel_real (x : ℝ) : (rootKernel x).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  simp only [rootKernel, SchwartzMap.fourierInv_coe]
  rw [Real.fourierInv_eq', ← integral_conj]
  have heq : (fun t : ℝ => (starRingEnd ℂ)
      (Complex.exp ((↑(2 * Real.pi * ⟪t, x⟫) * Complex.I)) • freqBump t)) =
      (fun t : ℝ => Complex.exp ((↑(2 * Real.pi * ⟪-t, x⟫) * Complex.I)) • freqBump (-t)) := by
    funext t
    simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, freqBump_real, freqBump_even, Real.inner_apply]
    congr 2
    push_cast
    ring
  rw [heq]
  change (∫ t : ℝ, (fun u : ℝ => Complex.exp ((↑(2 * Real.pi * ⟪u, x⟫) * Complex.I)) •
    freqBump u) (-t)) = (∫ t : ℝ, Complex.exp ((↑(2 * Real.pi * ⟪t, x⟫) * Complex.I)) •
    freqBump t)
  exact integral_neg_eq_self
    (fun u : ℝ => Complex.exp ((↑(2 * Real.pi * ⟪u, x⟫) * Complex.I)) • freqBump u)
    (volume : Measure ℝ)

theorem kernel_square (x : ℝ) : kernelComplex x = rootKernel x * rootKernel x := by
  simp only [kernelComplex, rootKernel, SchwartzMap.fourierInv_coe]
  simp only [Real.fourierInv_eq_fourier_neg]
  have heq : (squareFrequency : ℝ → ℂ) =
      ((freqBump : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] (freqBump : ℝ → ℂ)) := by
    funext t
    exact SchwartzMap.convolution_apply (ContinuousLinearMap.mul ℂ ℂ) freqBump freqBump t
  rw [heq, Real.fourier_mul_convolution_eq freqBump.integrable freqBump.integrable]

theorem kernel_nonneg (x : ℝ) : 0 ≤ kernel x := by
  unfold kernel
  rw [kernel_square, Complex.mul_re, rootKernel_real, mul_zero, sub_zero]
  exact mul_self_nonneg _

theorem kernel_integrable : Integrable kernel := by
  exact kernelComplex.integrable.re

theorem kernel_continuous : Continuous kernel := by
  exact Complex.continuous_re.comp kernelComplex.continuous

theorem rootKernel_zero : rootKernel 0 = (((∫ t : ℝ, bump t) : ℝ) : ℂ) := by
  simp only [rootKernel, SchwartzMap.fourierInv_coe]
  rw [Real.fourierInv_eq]
  simp [freqBump_apply]
  change (∫ t : ℝ, ((bump t : ℝ) : ℂ)) = (((∫ t : ℝ, bump t) : ℝ) : ℂ)
  exact integral_ofReal

theorem kernel_zero_pos : 0 < kernel 0 := by
  have h : 0 < ∫ t : ℝ, bump t := bump.integral_pos
  unfold kernel
  rw [kernel_square, rootKernel_zero, ← Complex.ofReal_mul, Complex.ofReal_re]
  positivity

theorem kernel_integral_pos : 0 < ∫ t : ℝ, kernel t := by
  exact integral_pos_of_integrable_nonneg_nonzero kernel_continuous kernel_integrable
    kernel_nonneg (ne_of_gt kernel_zero_pos)

end C4BandlimitedKernel

end C4BandlimitedKernelSection

section C4KernelDilationSection

/- Positive dilates of the fixed band-limited kernel. -/

open MeasureTheory Filter Topology Complex C4BandlimitedKernel
open scoped FourierTransform RealInnerProductSpace Convolution SchwartzMap ContDiff
namespace C4KernelDilation

noncomputable def scaledFrequencyFn (r : ℝ) (ξ : ℝ) : ℂ :=
  squareFrequency (r⁻¹ * ξ)

theorem scaledFrequencyFn_compact (r : ℝ) (hr : 0 < r) :
    HasCompactSupport (scaledFrequencyFn r) := by
  have h := squareFrequency_compact.comp_homeomorph
    (Homeomorph.mulLeft₀ r⁻¹ (inv_ne_zero hr.ne'))
  change HasCompactSupport (fun ξ : ℝ => squareFrequency (r⁻¹ * ξ)) at h ⊢
  exact h

theorem scaledFrequencyFn_smooth (r : ℝ) : ContDiff ℝ ∞ (scaledFrequencyFn r) := by
  change ContDiff ℝ ∞ (fun ξ : ℝ => squareFrequency (r⁻¹ * ξ))
  exact (squareFrequency.smooth ⊤).comp (contDiff_const.mul contDiff_id)

noncomputable def scaledFrequency (r : ℝ) (hr : 0 < r) : SchwartzMap ℝ ℂ :=
  (scaledFrequencyFn_compact r hr).toSchwartzMap (scaledFrequencyFn_smooth r)

theorem scaledFrequency_apply (r : ℝ) (hr : 0 < r) (ξ : ℝ) :
    scaledFrequency r hr ξ = squareFrequency (r⁻¹ * ξ) := rfl

theorem scaledFrequency_compact (r : ℝ) (hr : 0 < r) :
    HasCompactSupport (scaledFrequency r hr : ℝ → ℂ) := scaledFrequencyFn_compact r hr

theorem kernelComplex_real (t : ℝ) : kernelComplex t = (kernel t : ℂ) := by
  apply Complex.ext
  · rfl
  · rw [kernel_square, Complex.mul_im, rootKernel_real]
    simp

theorem scaled_fourierInv (r : ℝ) (hr : 0 < r) (t : ℝ) :
    (𝓕⁻ (scaledFrequency r hr) : SchwartzMap ℝ ℂ) t =
      ((r * kernel (r * t) : ℝ) : ℂ) := by
  simp only [SchwartzMap.fourierInv_coe]
  rw [Real.fourierInv_eq']
  let f : ℝ → ℂ := fun ξ => Complex.exp ((↑(2 * Real.pi * ⟪ξ, r * t⟫) * Complex.I)) •
    squareFrequency ξ
  have hi := Measure.integral_comp_mul_left f r⁻¹
  simp only [inv_inv, abs_of_pos hr] at hi
  calc
    _ = ∫ ξ : ℝ, f (r⁻¹ * ξ) := by
      apply integral_congr_ae
      filter_upwards [] with ξ
      dsimp only [f]
      rw [scaledFrequency_apply]
      congr 2
      simp only [Real.inner_apply]
      have hre : 2 * Real.pi * (r⁻¹ * ξ * (r * t)) = 2 * Real.pi * (ξ * t) := by
        field_simp
      rw [hre]
    _ = r • ∫ ξ : ℝ, f ξ := hi
    _ = (r : ℂ) * kernelComplex (r * t) := by
      rw [Complex.real_smul]
      congr 1
      change (∫ ξ : ℝ, Complex.exp ((↑(2 * Real.pi * ⟪ξ, r * t⟫) * Complex.I)) •
          squareFrequency ξ) = kernelComplex (r * t)
      simp only [kernelComplex, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    _ = _ := by
      rw [kernelComplex_real, ← Complex.ofReal_mul]

/-- Every positive dilation yields a vanishing smoothed ψ-error. -/
theorem dilated_complex_error_tendsto (r : ℝ) (hr : 0 < r) :
    Tendsto (fun x : ℝ => ∫ t in Set.Ioi (0 : ℝ), C4PsiLaplace.psiLogError t *
      ((r * kernel (r * (x - t)) : ℝ) : ℂ)) atTop (𝓝 0) := by
  have hh := C4SmoothedPsi.bandlimited_psi_error_tendsto (scaledFrequency r hr)
    (scaledFrequency_compact r hr)
  simpa only [scaled_fourierInv] using hh

end C4KernelDilation

end C4KernelDilationSection

section C4KernelAveragesSection

/- Real, rescaled positive-kernel averages of the normalized ψ error. -/

open MeasureTheory Filter Topology Complex C4BandlimitedKernel
open scoped FourierTransform RealInnerProductSpace Convolution SchwartzMap
namespace C4KernelAverages

noncomputable def psiError (t : ℝ) : ℝ := Chebyshev.psi (Real.exp t) / Real.exp t - 1
noncomputable def psiErrorPlus : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator psiError
noncomputable def errorBound : ℝ := Real.log 4 + 5

theorem errorBound_pos : 0 < errorBound := by dsimp [errorBound]; positivity

theorem psiError_measurable : Measurable psiError := by
  unfold psiError
  exact ((Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable).div
    Real.continuous_exp.measurable).sub measurable_const

theorem psiErrorPlus_measurable : Measurable psiErrorPlus :=
  psiError_measurable.indicator measurableSet_Ioi

theorem psiError_abs_le (t : ℝ) : |psiError t| ≤ errorBound := by
  have h := C4PsiLaplace.psiLogError_bound t
  change ‖((psiError t : ℝ) : ℂ)‖ ≤ errorBound at h
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  exact h

theorem psiErrorPlus_abs_le (t : ℝ) : |psiErrorPlus t| ≤ errorBound := by
  by_cases ht : t ∈ Set.Ioi (0 : ℝ)
  · simpa [psiErrorPlus, ht] using psiError_abs_le t
  · simp [psiErrorPlus, ht, errorBound_pos.le]

theorem complex_integrand_integrable (r : ℝ) (hr : 0 < r) (x : ℝ) :
    IntegrableOn (fun t : ℝ => C4PsiLaplace.psiLogError t *
      ((r * kernel (r * (x - t)) : ℝ) : ℂ)) (Set.Ioi 0) := by
  let S : SchwartzMap ℝ ℂ := 𝓕⁻ (C4KernelDilation.scaledFrequency r hr)
  have hS : Integrable (fun t : ℝ => S (x - t)) := S.integrable.comp_sub_left x
  have hG := hS.bdd_mul C4PsiLaplace.psiLogError_measurable.aestronglyMeasurable
    (Eventually.of_forall C4PsiLaplace.psiLogError_bound)
  have hG' := hG.mono_measure (Measure.restrict_le_self (s := Set.Ioi (0 : ℝ)))
  apply hG'.congr
  filter_upwards [] with t
  change C4PsiLaplace.psiLogError t *
    ((𝓕⁻ (C4KernelDilation.scaledFrequency r hr) : SchwartzMap ℝ ℂ) (x - t)) = _
  rw [C4KernelDilation.scaled_fourierInv]

theorem dilated_real_error_tendsto (r : ℝ) (hr : 0 < r) :
    Tendsto (fun x : ℝ => ∫ t in Set.Ioi (0 : ℝ), psiError t *
      (r * kernel (r * (x - t)))) atTop (𝓝 0) := by
  have hh := C4KernelDilation.dilated_complex_error_tendsto r hr
  have hh' := Complex.continuous_re.continuousAt.tendsto.comp hh
  change Tendsto (fun x : ℝ =>
    (∫ t in Set.Ioi (0 : ℝ), C4PsiLaplace.psiLogError t *
      ((r * kernel (r * (x - t)) : ℝ) : ℂ)).re) atTop (𝓝 (0 : ℂ).re) at hh'
  apply hh'.congr
  intro x
  change RCLike.re (∫ t in Set.Ioi (0 : ℝ), C4PsiLaplace.psiLogError t *
    ((r * kernel (r * (x - t)) : ℝ) : ℂ)) = _
  rw [← integral_re (complex_integrand_integrable r hr x)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change (((psiError t : ℝ) : ℂ) * ((r * kernel (r * (x - t)) : ℝ) : ℂ)).re = _
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

theorem convolution_change (r : ℝ) (hr : 0 < r) (x : ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), psiError t * (r * kernel (r * (x - t)))) =
      ∫ u : ℝ, psiErrorPlus (x - r⁻¹ * u) * kernel u := by
  let F : ℝ → ℝ := fun t => psiErrorPlus t * (r * kernel (r * (x - t)))
  let G : ℝ → ℝ := fun u => psiErrorPlus (x - r⁻¹ * u) * kernel u
  have hF : (∫ t in Set.Ioi (0 : ℝ), psiError t * (r * kernel (r * (x - t)))) =
      ∫ t : ℝ, F t := by
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [] with t
    simp only [F, psiErrorPlus, Set.indicator_mul_left]
  have hsub : (∫ t : ℝ, F t) = ∫ v : ℝ, F (x - v) :=
    (integral_sub_left_eq_self F volume x).symm
  have hi := Measure.integral_comp_mul_left G r
  rw [abs_of_pos (inv_pos.mpr hr)] at hi
  calc
    _ = ∫ t : ℝ, F t := hF
    _ = ∫ v : ℝ, F (x - v) := hsub
    _ = ∫ v : ℝ, r * G (r * v) := by
      apply integral_congr_ae
      filter_upwards [] with v
      dsimp [F, G]
      have hinv : r⁻¹ * (r * v) = v := by field_simp
      rw [hinv]
      ring_nf
    _ = r * ∫ v : ℝ, G (r * v) := integral_const_mul r _
    _ = r * (r⁻¹ * ∫ u : ℝ, G u) := by rw [hi]; rfl
    _ = ∫ u : ℝ, G u := by field_simp
    _ = _ := rfl

theorem kernel_average_tendsto (r : ℝ) (hr : 0 < r) :
    Tendsto (fun x : ℝ => ∫ u : ℝ, psiErrorPlus (x - r⁻¹ * u) * kernel u)
      atTop (𝓝 0) := by
  have hh := dilated_real_error_tendsto r hr
  exact hh.congr (convolution_change r hr)

theorem kernel_average_integrable (r x : ℝ) :
    Integrable (fun u : ℝ => psiErrorPlus (x - r⁻¹ * u) * kernel u) := by
  have hm : Measurable (fun u : ℝ => psiErrorPlus (x - r⁻¹ * u)) :=
    psiErrorPlus_measurable.comp (by fun_prop)
  apply kernel_integrable.bdd_mul hm.aestronglyMeasurable
  filter_upwards [] with u
  simpa [Real.norm_eq_abs] using psiErrorPlus_abs_le (x - r⁻¹ * u)

end C4KernelAverages

end C4KernelAveragesSection

section C4TauberCoreSection

/- Quantitative positive-kernel estimates for the remaining Tauberian step. -/

open MeasureTheory Filter Topology C4BandlimitedKernel C4KernelAverages
open scoped Chebyshev
namespace C4TauberCore

/-- The tail of the nonnegative kernel has arbitrarily small mass. -/
theorem kernel_tail_small (η : ℝ) (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∫ u in (Set.Icc (-R) R)ᶜ, kernel u < η := by
  have hright : Tendsto (fun R : ℝ => ∫ u in Set.Ioi R, kernel u) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have hleft : Tendsto (fun R : ℝ => ∫ u in Set.Iio (-R), kernel u) atTop (𝓝 0) :=
    tendsto_integral_Iio_zero tendsto_neg_atTop_atBot
  have hr := hright.eventually_lt_const (show (0 : ℝ) < η / 2 by linarith)
  have hl := hleft.eventually_lt_const (show (0 : ℝ) < η / 2 by linarith)
  have hevent : ∀ᶠ R : ℝ in atTop, 0 < R ∧
      (∫ u in Set.Ioi R, kernel u) < η / 2 ∧
      (∫ u in Set.Iio (-R), kernel u) < η / 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hr, hl] with R hR hrightR hleftR
    exact ⟨hR, hrightR, hleftR⟩
  obtain ⟨R, hR, hrightR, hleftR⟩ := hevent.exists
  have hcompl : (Set.Icc (-R) R)ᶜ = Set.Iio (-R) ∪ Set.Ioi R := by
    ext u
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    push Not
    constructor
    · intro h
      by_cases hu : u < -R
      · exact Or.inl hu
      · exact Or.inr (h (le_of_not_gt hu))
    · intro h hu
      rcases h with h | h
      · exact ((not_le_of_gt h) hu).elim
      · exact h
  have hdisj : Disjoint (Set.Iio (-R)) (Set.Ioi R) := by
    apply Set.disjoint_left.2
    intro u hu hu'
    simp only [Set.mem_Iio] at hu
    simp only [Set.mem_Ioi] at hu'
    linarith
  refine ⟨R, hR, ?_⟩
  rw [hcompl, setIntegral_union hdisj measurableSet_Ioi
    (kernel_integrable.integrableOn)
    (kernel_integrable.integrableOn)]
  linarith

/-- A lower local bound is preserved by the positive kernel, up to its tail. -/
theorem average_lower (r x R a : ℝ) (_hR : 0 < R)
    (hlocal : ∀ u ∈ Set.Icc (-R) R, a ≤ psiErrorPlus (x - r⁻¹ * u)) :
    a * (∫ u in Set.Icc (-R) R, kernel u) -
      errorBound * (∫ u in (Set.Icc (-R) R)ᶜ, kernel u) ≤
        ∫ u : ℝ, psiErrorPlus (x - r⁻¹ * u) * kernel u := by
  let S := Set.Icc (-R) R
  let f : ℝ → ℝ := fun u => psiErrorPlus (x - r⁻¹ * u) * kernel u
  have hf : Integrable f := kernel_average_integrable r x
  have hpos : ∫ u in S, a * kernel u ≤ ∫ u in S, f u := by
    apply setIntegral_mono_on ((kernel_integrable.const_mul a).integrableOn)
      (hf.integrableOn) measurableSet_Icc
    intro u hu
    dsimp [f]
    exact mul_le_mul_of_nonneg_right (hlocal u hu) (kernel_nonneg u)
  have htail : ∫ u in Sᶜ, (-errorBound) * kernel u ≤ ∫ u in Sᶜ, f u := by
    apply setIntegral_mono_on ((kernel_integrable.const_mul (-errorBound)).integrableOn)
      (hf.integrableOn) measurableSet_Icc.compl
    intro u hu
    dsimp [f]
    have hg := (abs_le.mp (psiErrorPlus_abs_le (x - r⁻¹ * u))).1
    exact mul_le_mul_of_nonneg_right hg (kernel_nonneg u)
  rw [integral_const_mul] at hpos htail
  have he := integral_add_compl (s := S) measurableSet_Icc hf
  change (∫ u in S, f u) + (∫ u in Sᶜ, f u) = ∫ u, f u at he
  change a * (∫ u in S, kernel u) - errorBound * (∫ u in Sᶜ, kernel u) ≤ ∫ u, f u
  linarith

/-- An upper local bound is preserved by the positive kernel, up to its tail. -/
theorem average_upper (r x R a : ℝ) (_hR : 0 < R)
    (hlocal : ∀ u ∈ Set.Icc (-R) R, psiErrorPlus (x - r⁻¹ * u) ≤ a) :
    (∫ u : ℝ, psiErrorPlus (x - r⁻¹ * u) * kernel u) ≤
      a * (∫ u in Set.Icc (-R) R, kernel u) +
        errorBound * (∫ u in (Set.Icc (-R) R)ᶜ, kernel u) := by
  let S := Set.Icc (-R) R
  let f : ℝ → ℝ := fun u => psiErrorPlus (x - r⁻¹ * u) * kernel u
  have hf : Integrable f := kernel_average_integrable r x
  have hpos : ∫ u in S, f u ≤ ∫ u in S, a * kernel u := by
    apply setIntegral_mono_on (hf.integrableOn)
      ((kernel_integrable.const_mul a).integrableOn) measurableSet_Icc
    intro u hu
    dsimp [f]
    exact mul_le_mul_of_nonneg_right (hlocal u hu) (kernel_nonneg u)
  have htail : ∫ u in Sᶜ, f u ≤ ∫ u in Sᶜ, errorBound * kernel u := by
    apply setIntegral_mono_on (hf.integrableOn)
      ((kernel_integrable.const_mul errorBound).integrableOn) measurableSet_Icc.compl
    intro u hu
    dsimp [f]
    have hg := (abs_le.mp (psiErrorPlus_abs_le (x - r⁻¹ * u))).2
    exact mul_le_mul_of_nonneg_right hg (kernel_nonneg u)
  rw [integral_const_mul] at hpos htail
  have he := integral_add_compl (s := S) measurableSet_Icc hf
  change (∫ u in S, f u) + (∫ u in Sᶜ, f u) = ∫ u, f u at he
  change (∫ u, f u) ≤ a * (∫ u in S, kernel u) + errorBound * (∫ u in Sᶜ, kernel u)
  linarith

noncomputable def psiRatio (t : ℝ) : ℝ := Chebyshev.psi (Real.exp t) / Real.exp t

theorem psiRatio_nonneg (t : ℝ) : 0 ≤ psiRatio t :=
  div_nonneg (Chebyshev.psi_nonneg _) (Real.exp_pos _).le

theorem psiRatio_le {s t : ℝ} (hst : s ≤ t) :
    psiRatio s ≤ psiRatio t * Real.exp (t - s) := by
  have hpsi := Chebyshev.psi_mono (Real.exp_le_exp.mpr hst)
  calc
    psiRatio s ≤ Chebyshev.psi (Real.exp t) / Real.exp s :=
      div_le_div_of_nonneg_right hpsi (Real.exp_pos s).le
    _ = psiRatio t * Real.exp (t - s) := by
      dsimp [psiRatio]
      rw [Real.exp_sub]
      field_simp

theorem psiError_eq_ratio (t : ℝ) : psiError t = psiRatio t - 1 := rfl

theorem exp_control (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      (1 + ε / 2) * Real.exp δ < 1 + ε ∧
      (1 - ε) * Real.exp δ < 1 - ε / 2 := by
  have hc₁ : Continuous (fun δ : ℝ => (1 + ε / 2) * Real.exp δ) := by fun_prop
  have hc₂ : Continuous (fun δ : ℝ => (1 - ε) * Real.exp δ) := by fun_prop
  have h₁ := (hc₁.tendsto 0).eventually_lt_const
    (show (1 + ε / 2) * Real.exp 0 < 1 + ε by simp; linarith)
  have h₂ := (hc₂.tendsto 0).eventually_lt_const
    (show (1 - ε) * Real.exp 0 < 1 - ε / 2 by simp; linarith)
  have he : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧
      (1 + ε / 2) * Real.exp δ < 1 + ε ∧
      (1 - ε) * Real.exp δ < 1 - ε / 2 := by
    filter_upwards [eventually_mem_nhdsWithin,
      h₁.filter_mono nhdsWithin_le_nhds, h₂.filter_mono nhdsWithin_le_nhds] with δ hd hδ₁ hδ₂
    exact ⟨hd, hδ₁, hδ₂⟩
  exact he.exists

theorem error_above_persists {ε δ x y : ℝ} (_hε : 0 < ε)
    (hδ : (1 + ε / 2) * Real.exp δ < 1 + ε)
    (hxy : x ≤ y) (hy : y ≤ x + δ) (hx : ε ≤ psiError x) :
    ε / 2 < psiError y := by
  have hr := psiRatio_le hxy
  have hex : Real.exp (y - x) ≤ Real.exp δ := Real.exp_le_exp.mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hex (psiRatio_nonneg y)
  have hx' : 1 + ε ≤ psiRatio x := by rw [psiError_eq_ratio] at hx; linarith
  by_contra hbad
  have hy' : psiRatio y ≤ 1 + ε / 2 := by
    rw [psiError_eq_ratio] at hbad
    linarith
  have hmul' := mul_le_mul_of_nonneg_right hy' (Real.exp_pos δ).le
  linarith

theorem error_below_persists {ε δ x y : ℝ} (_hε : 0 < ε)
    (hδ : (1 - ε) * Real.exp δ < 1 - ε / 2)
    (hy : x - δ ≤ y) (hyx : y ≤ x) (hx : psiError x ≤ -ε) :
    psiError y < -(ε / 2) := by
  have hr := psiRatio_le hyx
  have hex : Real.exp (x - y) ≤ Real.exp δ := Real.exp_le_exp.mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hex (psiRatio_nonneg x)
  have hx' : psiRatio x ≤ 1 - ε := by rw [psiError_eq_ratio] at hx; linarith
  have hmul' := mul_le_mul_of_nonneg_right hx' (Real.exp_pos δ).le
  rw [psiError_eq_ratio]
  linarith

end C4TauberCore

end C4TauberCoreSection

section C4TauberPointwiseSection

/- The pointwise Tauberian conclusion from positive band-limited ψ averages. -/

open MeasureTheory Filter Topology C4BandlimitedKernel C4KernelAverages C4TauberCore
open scoped Chebyshev
namespace C4TauberPointwise

/-- Choose a central interval whose mass dominates its tail by a fixed margin. -/
theorem kernel_mass_margin (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧
      ε * (∫ u : ℝ, kernel u) / 4 <
        (ε / 2) * (∫ u in Set.Icc (-R) R, kernel u) -
          errorBound * (∫ u in (Set.Icc (-R) R)ᶜ, kernel u) := by
  let J : ℝ := ∫ u : ℝ, kernel u
  let D : ℝ := errorBound + ε + 1
  let η : ℝ := ε * J / (4 * D)
  have hJ : 0 < J := kernel_integral_pos
  have hD : 0 < D := by dsimp [D]; linarith [errorBound_pos]
  have hη : 0 < η := by dsimp [η]; positivity
  have hcoef : 0 < errorBound + ε / 2 := by linarith [errorBound_pos]
  have hcoefD : errorBound + ε / 2 < D := by dsimp [D]; linarith
  have hηD : η * D = ε * J / 4 := by
    dsimp [η]
    field_simp
  have hmargin : (errorBound + ε / 2) * η < ε * J / 4 := by
    have hh := mul_lt_mul_of_pos_right hcoefD hη
    nlinarith [hh, hηD]
  obtain ⟨R, hR, htail⟩ := kernel_tail_small η hη
  refine ⟨R, hR, ?_⟩
  have hmass := integral_add_compl (s := Set.Icc (-R) R) measurableSet_Icc kernel_integrable
  change (∫ u in Set.Icc (-R) R, kernel u) +
    (∫ u in (Set.Icc (-R) R)ᶜ, kernel u) = J at hmass
  have htail' := mul_lt_mul_of_pos_left htail hcoef
  change ε * J / 4 < _
  nlinarith [hmargin, htail', hmass]

/-- The normalized ψ-error tends to zero on logarithmic scale. -/
theorem psiError_tendsto : Tendsto psiError atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ, hδ, hδupper, hδlower⟩ := exp_control ε hε
  obtain ⟨R, hR, hmargin⟩ := kernel_mass_margin ε hε
  let J : ℝ := ∫ u : ℝ, kernel u
  let r : ℝ := 2 * (R + 1) / δ
  have hJ : 0 < J := kernel_integral_pos
  have hr : 0 < r := by dsimp [r]; positivity
  have hrδ : r * δ = 2 * (R + 1) := by dsimp [r]; field_simp
  have hw : R * r⁻¹ ≤ δ / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hr]
    nlinarith [hrδ]
  have hu (u : ℝ) (hu : u ∈ Set.Icc (-R) R) :
      -(δ / 2) ≤ r⁻¹ * u ∧ r⁻¹ * u ≤ δ / 2 := by
    have hinv : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
    have hl := mul_le_mul_of_nonneg_left hu.1 hinv
    have hh := mul_le_mul_of_nonneg_left hu.2 hinv
    have hcomm : r⁻¹ * R = R * r⁻¹ := mul_comm _ _
    constructor <;> nlinarith [hl, hh, hw, hcomm]
  have hscale : 0 < ε * J / 4 := by positivity
  have hplus : Tendsto (fun x : ℝ =>
      ∫ u : ℝ, psiErrorPlus (x + δ / 2 - r⁻¹ * u) * kernel u) atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => x + δ / 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop (δ / 2) tendsto_id
    exact (kernel_average_tendsto r hr).comp ht
  have hminus : Tendsto (fun x : ℝ =>
      ∫ u : ℝ, psiErrorPlus (x - δ / 2 - r⁻¹ * u) * kernel u) atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => x - δ / 2) atTop atTop := by
      simpa [sub_eq_add_neg] using
        (tendsto_atTop_add_const_right atTop (-(δ / 2)) (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop))
    exact (kernel_average_tendsto r hr).comp ht
  have hupper := hplus.eventually_lt_const hscale
  have hlower := hminus.eventually_const_lt (show - (ε * J / 4) < 0 by linarith)
  filter_upwards [hupper, hlower, eventually_gt_atTop δ] with x hupperx hlowerx hxlarge
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor
  · by_contra hbad
    have hx : psiError x ≤ -ε := le_of_not_gt hbad
    have hlocal : ∀ u ∈ Set.Icc (-R) R,
        psiErrorPlus ((x - δ / 2) - r⁻¹ * u) ≤ -(ε / 2) := by
      intro u hu'
      obtain ⟨hul, huu⟩ := hu u hu'
      let y : ℝ := x - δ / 2 - r⁻¹ * u
      have hy0 : 0 < y := by dsimp [y]; linarith
      have hyl : x - δ ≤ y := by dsimp [y]; linarith
      have hyu : y ≤ x := by dsimp [y]; linarith
      have hp := error_below_persists hε hδlower hyl hyu hx
      change psiErrorPlus y ≤ -(ε / 2)
      rw [psiErrorPlus, Set.indicator_of_mem (show y ∈ Set.Ioi (0 : ℝ) from hy0)]
      exact hp.le
    have hbound := average_upper r (x - δ / 2) R (-(ε / 2)) hR hlocal
    change ε * J / 4 < _ at hmargin
    linarith
  · by_contra hbad
    have hx : ε ≤ psiError x := le_of_not_gt hbad
    have hlocal : ∀ u ∈ Set.Icc (-R) R,
        ε / 2 ≤ psiErrorPlus ((x + δ / 2) - r⁻¹ * u) := by
      intro u hu'
      obtain ⟨hul, huu⟩ := hu u hu'
      let y : ℝ := x + δ / 2 - r⁻¹ * u
      have hy0 : 0 < y := by dsimp [y]; linarith
      have hyl : x ≤ y := by dsimp [y]; linarith
      have hyu : y ≤ x + δ := by dsimp [y]; linarith
      have hp := error_above_persists hε hδupper hyl hyu hx
      change ε / 2 ≤ psiErrorPlus y
      rw [psiErrorPlus, Set.indicator_of_mem (show y ∈ Set.Ioi (0 : ℝ) from hy0)]
      exact hp.le
    have hbound := average_lower r (x + δ / 2) R (ε / 2) hR hlocal
    change ε * J / 4 < _ at hmargin
    linarith

end C4TauberPointwise

end C4TauberPointwiseSection

section C4CompleteSection

/- Bridge the unconditional ψ asymptotic to the C₄ extremal asymptotic. -/

open Filter Topology SimpleGraph

namespace C4Complete

/-- The logarithmic-scale Tauberian result is equivalent to ψ(x)/x → 1. -/
theorem psi_ratio_tendsto :
    Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (𝓝 1) := by
  have h := C4TauberPointwise.psiError_tendsto.comp Real.tendsto_log_atTop
  have h' := h.add (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1))
  change Tendsto (fun x : ℝ => C4KernelAverages.psiError (Real.log x) + 1)
    atTop (𝓝 (0 + 1)) at h'
  have heq : ∀ᶠ x : ℝ in atTop,
      C4KernelAverages.psiError (Real.log x) + 1 = Chebyshev.psi x / x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp [C4KernelAverages.psiError, Real.exp_log hx]
  simpa only [zero_add] using h'.congr' heq

/-- The contribution of higher prime powers is negligible compared to x. -/
theorem psi_sub_theta_ratio_tendsto :
    Tendsto (fun x : ℝ => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hs : Tendsto (fun x : ℝ => C * (Real.sqrt x / x)) atTop (𝓝 0) := by
    have hi := Real.tendsto_sqrt_atTop.inv_tendsto_atTop
    change Tendsto (fun x : ℝ => (Real.sqrt x)⁻¹) atTop (𝓝 0) at hi
    have hi' := hi.const_mul C
    simpa only [Real.sqrt_div_self, mul_zero] using hi'
  apply squeeze_zero' ?_ ?_ hs
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hh := div_le_div_of_nonneg_right (hC x) hx.le
    simpa only [mul_div_assoc] using hh

/-- The Chebyshev θ form of the prime number theorem, proved from zeta
    nonvanishing and the Tauberian development above. -/
theorem theta_ratio_tendsto :
    Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1) := by
  have h := psi_ratio_tendsto.sub psi_sub_theta_ratio_tendsto
  have heq : (fun x : ℝ => Chebyshev.psi x / x -
      (Chebyshev.psi x - Chebyshev.theta x) / x) =
      (fun x : ℝ => Chebyshev.theta x / x) := by
    funext x
    rw [sub_div]
    ring
  rw [heq] at h
  simpa only [sub_zero] using h

/-- Relative prime gaps, now unconditional. -/
theorem relative_prime_gaps : C4Investigation.RelativePrimeGap :=
  C4Investigation.relative_prime_gaps_of_theta_asymptotic theta_ratio_tendsto

/-- The sharp C₄ extremal asymptotic, without a prime-gap or PNT hypothesis. -/
theorem c4_equivalent :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n C4Investigation.C4 : ℝ))
      (fun n : ℕ => (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) :=
  C4Investigation.c4_equivalent_of_theta_asymptotic theta_ratio_tendsto

/-- The same result stated directly with `cycleGraph 4`. -/
theorem cycleGraph_four_equivalent :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n (cycleGraph 4) : ℝ))
      (fun n : ℕ => (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) :=
  c4_equivalent

/-- Equivalently, the normalized extremal number converges to one. -/
theorem normalized_c4_tendsto :
    Tendsto C4Investigation.normalizedC4 atTop (𝓝 1) := by
  have hden : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [C4Investigation.nat_rpow_three_halves]
    positivity
  exact (Asymptotics.isEquivalent_iff_tendsto_one hden).1 c4_equivalent

/-- The C₄ instance of the power-law assertion, with its exact parameters. -/
theorem c4_power_law :
    ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
      Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (extremalNumber n C4Investigation.C4 : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ α) :=
  ⟨3 / 2, 1 / 2, by norm_num, by norm_num, c4_equivalent⟩


end C4Complete

end C4CompleteSection
