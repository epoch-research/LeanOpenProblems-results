import Submission.GPY.PerronPole
import Submission.GPY.SWComponents

/-!
# The principal character: a pole-subtracted contour estimate

The negative logarithmic derivative of `(s-1) ζ(s)` is holomorphic wherever
that entire pole-removed function is nonzero, including at `s=1`.  The
remaining simple pole is evaluated by `GPY.PerronPole`.  Thus an explicit
zero-free rectangle and a bound for the regularized logarithmic derivative
imply an explicit bound for `|ψ(N)-N|`.  No such quantitative rectangle is
asserted unconditionally here.
-/

open Complex Real Set Filter MeasureTheory intervalIntegral
open scoped Topology ArithmeticFunction
set_option maxHeartbeats 9000000
namespace GPY.PrincipalContour
open GPY.ArithmeticPerron GPY.PerronKernel GPY.PerronHalf GPY.PerronPole
open GPY.CharacterPerron GPY.CharacterContour GPY.ContourShift
open GPY.PrimePowersCharacters GPY.ScaleBounds GPY.SWComponents

/-- The entire pole-removed L-function at conductor one. -/
noncomputable def zetaRegularized : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ 1

/-- The negative logarithmic derivative after removing the zeta pole. -/
noncomputable def zetaRegularizedLogDeriv (s : ℂ) : ℂ :=
  -deriv zetaRegularized s / zetaRegularized s

/-- The pole-removed negative logarithmic derivative is holomorphic on
any set on which the regularized zeta function does not vanish. -/
theorem differentiableOn_zetaRegularizedLogDeriv (S : Set ℂ)
    (hzero : ∀ s ∈ S, zetaRegularized s ≠ 0) :
    DifferentiableOn ℂ zetaRegularizedLogDeriv S := by
  have hL : Differentiable ℂ zetaRegularized :=
    DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
  unfold zetaRegularizedLogDeriv
  exact hL.deriv.differentiableOn.neg.div hL.differentiableOn hzero

/-- On the Perron starting line, the principal logarithmic derivative is the
sum of its residue `1/(s-1)` and the regularized derivative. -/
theorem negLogDeriv_one_eq_pole_add (s : ℂ) (hs : 1 < s.re) :
    negLogDeriv (1 : DirichletCharacter ℂ 1) s =
      (s - 1)⁻¹ + zetaRegularizedLogDeriv s := by
  have hs1 : s ≠ 1 := by intro he; subst s; simp at hs
  have hs0 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hL : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (Or.inr hs1) hs.le
  have hreg : zetaRegularized s = (s - 1) *
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s := by
    simp [zetaRegularized, DirichletCharacter.LFunctionTrivChar₁,
      Function.update_of_ne hs1, DirichletCharacter.LFunctionTrivChar]
  unfold negLogDeriv zetaRegularizedLogDeriv
  rw [show deriv zetaRegularized s = (s - 1) *
      deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s +
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s from
    DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hs1, hreg]
  field_simp
  <;> ring

/-- At a half-integer cutoff the pole main term differs from the natural
endpoint by exactly one half. -/
theorem norm_poleIntegral_sub_nat_le (N : ℕ) (c H : ℝ)
    (hN : 1 ≤ N) (hc : 1 < c) (hH : 0 < H) :
    ‖poleIntegral (halfCutoff N) c H - (N : ℂ)‖ ≤
      1 / 2 + 2 * (halfCutoff N) ^ c /
        (Real.pi * H * Real.log (halfCutoff N)) := by
  have hx : 1 < halfCutoff N := by
    have hnr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp [halfCutoff]
    linarith
  have h := norm_poleIntegral_sub_main_le (halfCutoff N) c H hx hc hH
  have hdist : ‖((halfCutoff N - 1 : ℝ) : ℂ) - (N : ℂ)‖ = (1 / 2 : ℝ) := by
    have heq : ((halfCutoff N - 1 : ℝ) : ℂ) - (N : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by
      simp only [halfCutoff, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_natCast,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_neg]
      ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  calc
    _ = ‖(poleIntegral (halfCutoff N) c H - ((halfCutoff N - 1 : ℝ) : ℂ)) +
          (((halfCutoff N - 1 : ℝ) : ℂ) - (N : ℂ))‖ := by congr 1; ring
    _ ≤ ‖poleIntegral (halfCutoff N) c H - ((halfCutoff N - 1 : ℝ) : ℂ)‖ +
          ‖((halfCutoff N - 1 : ℝ) : ℂ) - (N : ℂ)‖ := norm_add_le _ _
    _ ≤ _ := by rw [hdist]; linarith

/-- Split the normalized principal integral into its pole contribution and
the integral of the holomorphic remainder. -/
theorem principal_integral_split (x b c H : ℝ) (hx : 0 < x) (hb : 0 < b)
    (hbc : b ≤ c) (hc : 1 < c) (hH : 0 < H)
    (hzero : ∀ s ∈ contourRectangle b c H, zetaRegularized s ≠ 0) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ in (-H)..H,
          negLogDeriv (1 : DirichletCharacter ℂ 1) (verticalLine c t) *
            perronIntegrand x c t) =
      poleIntegral x c H + ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ in (-H)..H,
          zetaRegularizedLogDeriv (verticalLine c t) * perronIntegrand x c t) := by
  have hR := differentiableOn_zetaRegularizedLogDeriv (contourRectangle b c H) hzero
  have hline : ContinuousOn (fun t : ℝ => zetaRegularizedLogDeriv (verticalLine c t))
      (Set.uIcc (-H) H) := by
    apply hR.continuousOn.comp (continuous_verticalLine c).continuousOn
    intro t ht
    have ht' : t ∈ Set.Icc (-H) H := by
      simpa only [Set.uIcc_of_le (show -H ≤ H by linarith)] using ht
    simp only [contourRectangle, Complex.mem_reProdIm, Set.mem_Icc, verticalLine_re]
    have him : (verticalLine c t).im = t := by simp [verticalLine]
    rw [him]
    exact ⟨⟨hbc, le_rfl⟩, ht'⟩
  have hregInt : IntervalIntegrable
      (fun t : ℝ => zetaRegularizedLogDeriv (verticalLine c t) * perronIntegrand x c t)
      volume (-H) H :=
    (hline.mul (continuous_perronIntegrand hx.ne' (by linarith : c ≠ 0)).continuousOn).intervalIntegrable
  have hI₁ := intervalIntegrable_perronIntegrand hx.ne' (by linarith : c - 1 ≠ 0) (-H) H
  have hI₂ := intervalIntegrable_perronIntegrand hx.ne' (by linarith : c ≠ 0) (-H) H
  have hpoleInt : IntervalIntegrable
      (fun t : ℝ => (verticalLine c t - 1)⁻¹ * perronIntegrand x c t) volume (-H) H := by
    have heq : (fun t : ℝ => (verticalLine c t - 1)⁻¹ * perronIntegrand x c t) =
        fun t : ℝ => (x : ℂ) * perronIntegrand x (c - 1) t - perronIntegrand x c t := by
      funext t
      exact poleIntegrand_eq x c t hx hc
    rw [heq]
    exact (hI₁.const_mul _).sub hI₂
  have heq : (∫ t : ℝ in (-H)..H,
      negLogDeriv (1 : DirichletCharacter ℂ 1) (verticalLine c t) * perronIntegrand x c t) =
      ∫ t : ℝ in (-H)..H,
        ((verticalLine c t - 1)⁻¹ * perronIntegrand x c t +
          zetaRegularizedLogDeriv (verticalLine c t) * perronIntegrand x c t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [negLogDeriv_one_eq_pole_add _ (by simpa [verticalLine_re] using hc)]
    ring
  rw [heq, intervalIntegral.integral_add hpoleInt hregInt, poleIntegral]
  ring

/-- The Chebyshev `ψ` error is bounded by the shifted regularized contour,
the uniform Perron error, and the explicit simple-pole error. -/
theorem exists_psi_bound_of_rectangle :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (b H M : ℝ), 1 ≤ N → 0 < b →
      b ≤ 1 + (logScale (N + 1))⁻¹ → 0 < H → 0 ≤ M →
      (∀ s ∈ contourRectangle b (1 + (logScale (N + 1))⁻¹) H,
        zetaRegularized s ≠ 0) →
      (∀ s ∈ contourRectangle b (1 + (logScale (N + 1))⁻¹) H,
        ‖zetaRegularizedLogDeriv s‖ ≤ M) →
      |Chebyshev.psi (N : ℝ) - (N : ℝ)| ≤
        (M * (halfCutoff N) ^ b / b) * (2 * H) +
        2 * ((M * (halfCutoff N) ^ (1 + (logScale (N + 1))⁻¹) / H) *
          (1 + (logScale (N + 1))⁻¹ - b)) +
        K * ((N + 1 : ℕ) : ℝ) * logScale (N + 1) ^ 2 / H +
        (1 / 2 + 2 * (halfCutoff N) ^ (1 + (logScale (N + 1))⁻¹) /
          (Real.pi * H * Real.log (halfCutoff N))) := by
  obtain ⟨K, hK, hPerron⟩ := exists_uniform_character_perron
  refine ⟨K, hK, ?_⟩
  intro N b H M hN hb hbc hH hM hzero hbound
  let c := 1 + (logScale (N + 1))⁻¹
  have hc : 1 < c := by
    have hL : 0 < logScale (N + 1) := by have := logScale_ge_one (N + 1); linarith
    dsimp [c]; have := inv_pos.mpr hL; linarith
  have hx : 1 < halfCutoff N := by
    have hnr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp [halfCutoff]; linarith
  let P : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    (∫ t : ℝ in (-H)..H,
      negLogDeriv (1 : DirichletCharacter ℂ 1) (verticalLine c t) *
        perronIntegrand (halfCutoff N) c t)
  let R : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    (∫ t : ℝ in (-H)..H,
      zetaRegularizedLogDeriv (verticalLine c t) * perronIntegrand (halfCutoff N) c t)
  have hsplit : P = poleIntegral (halfCutoff N) c H + R :=
    principal_integral_split (halfCutoff N) b c H (by linarith) hb hbc hc hH hzero
  have hR := differentiableOn_zetaRegularizedLogDeriv (contourRectangle b c H) hzero
  have hedge := norm_verticalIntegral_le_of_rectangle zetaRegularizedLogDeriv (halfCutoff N)
    b c H M hx.le hb hbc hH hM hR hbound
  have hnormR : ‖R‖ ≤ (M * (halfCutoff N) ^ b / b) * (2 * H) +
      2 * ((M * (halfCutoff N) ^ c / H) * (c - b)) := by
    dsimp [R]
    rw [norm_mul]
    calc
      _ ≤ 1 * ‖∫ t : ℝ in (-H)..H,
          zetaRegularizedLogDeriv (verticalLine c t) * perronIntegrand (halfCutoff N) c t‖ :=
        mul_le_mul_of_nonneg_right norm_perron_normalizer_le_one (norm_nonneg _)
      _ ≤ _ := by simpa using hedge
  have herr := hPerron 1 (1 : DirichletCharacter ℂ 1) N H hH
  change ‖P - psiCharacterSum 1 N (1 : DirichletCharacter ℂ 1)‖ ≤
    K * ((N + 1 : ℕ) : ℝ) * logScale (N + 1) ^ 2 / H at herr
  rw [psiCharacterSum_one] at herr
  have hpole := norm_poleIntegral_sub_nat_le N c H hN hc hH
  have heq : |Chebyshev.psi (N : ℝ) - (N : ℝ)| =
      ‖((Chebyshev.psi (N : ℝ) : ℂ) - (N : ℂ))‖ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [heq]
  have hid : (Chebyshev.psi (N : ℝ) : ℂ) - (N : ℂ) =
      - (P - (Chebyshev.psi (N : ℝ) : ℂ)) + R +
        (poleIntegral (halfCutoff N) c H - (N : ℂ)) := by rw [hsplit]; ring
  rw [hid]
  calc
    _ ≤ ‖- (P - (Chebyshev.psi (N : ℝ) : ℂ)) + R‖ +
        ‖poleIntegral (halfCutoff N) c H - (N : ℂ)‖ := norm_add_le _ _
    _ ≤ (‖P - (Chebyshev.psi (N : ℝ) : ℂ)‖ + ‖R‖) +
        ‖poleIntegral (halfCutoff N) c H - (N : ℂ)‖ := by
      gcongr
      simpa only [norm_neg] using norm_add_le (- (P - (Chebyshev.psi (N : ℝ) : ℂ))) R
    _ ≤ _ := by linarith

#print axioms differentiableOn_zetaRegularizedLogDeriv
#print axioms negLogDeriv_one_eq_pole_add
#print axioms norm_poleIntegral_sub_nat_le
#print axioms principal_integral_split
#print axioms exists_psi_bound_of_rectangle
end GPY.PrincipalContour
