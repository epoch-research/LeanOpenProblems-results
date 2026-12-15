import Submission.GPY.CharacterNonrealZeroFree
import Submission.GPY.CharacterContourScale
import Submission.GPY.ZetaContourControl

/-!
# Unconditional contour control for nonreal characters

The uniform 3-4-1 argument covers every Dirichlet character with `χ² ≠ 1`.
For polylogarithmic moduli its logarithmic-power zero-free strip contains the
slow Perron contour, and the logarithmic derivative is polynomially bounded
there.  No Siegel--Walfisz or exceptional-zero hypothesis is used.
-/

open Complex Real Set Filter Finset
open scoped Topology
set_option maxHeartbeats 10000000
namespace GPY.NonrealContourControl
open GPY.CharacterNonrealZeroFree GPY.CharacterContourScale GPY.ZetaContourControl
open GPY.ZetaZeroFreeConstants GPY.ZetaThreeFourOne GPY.ContourScale GPY.ContourShift
open GPY.ScaleBounds GPY.CharacterContour

/-- Uniform zero-free rectangles and logarithmic-derivative bounds for all
characters whose square is nonprincipal, in each fixed polylogarithmic
modulus range. -/
theorem nonreal_contour_control (D : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (q : ℕ) [NeZero q], q ∈ Finset.Icc 2 ⌊logScale N ^ D⌋₊ →
        ∀ χ : DirichletCharacter ℂ q, χ ^ 2 ≠ 1 →
          ∀ s ∈ contourRectangle (contourLeft 1 N) (contourRight N) (contourHeight 1 N),
            DirichletCharacter.LFunction χ s ≠ 0 ∧
              ‖negLogDeriv χ s‖ ≤ C * logScale (N + 1) ^ 9 := by
  obtain ⟨A, hA, hreal⟩ := exists_zeta_real_norm_bound
  let C₁ : ℝ := 2 * zetaD * zetaK A
  let C : ℝ := C₁ * characterLogConstant D ^ 9
  have hA0 : 0 ≤ A := by linarith
  have hC₁ : 0 ≤ C₁ := by
    dsimp [C₁]
    have := zetaD_pos
    have := zetaK_pos A hA0
    positivity
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg hC₁ (pow_nonneg (by have := characterLogConstant_ge_one D; linarith) _)
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_contourLeft_in_character_strip D A hA0,
    eventually_contourRight_le_three_halves] with N hleft hright q hq0 hq χ hsq s hs
  let Q := logScale (N + 1)
  let H := contourHeight 1 N
  let M := characterHeightIndex D N
  have hQ : 1 ≤ Q := logScale_ge_one (N + 1)
  have hLN : 0 ≤ logScale N := by have := logScale_ge_one N; linarith
  have hfloor : (q : ℝ) ≤ logScale N ^ D := by
    have hqle : q ≤ ⌊logScale N ^ D⌋₊ := (Finset.mem_Icc.mp hq).2
    have hcast : (q : ℝ) ≤ (⌊logScale N ^ D⌋₊ : ℝ) := by exact_mod_cast hqle
    exact hcast.trans (Nat.floor_le (pow_nonneg hLN _))
  have hqbound : (q : ℝ) ≤ Q ^ D := by
    have hmono := GPY.CharacterConvolution.logScale_mono (Nat.le_succ N)
    have hp := pow_le_pow_left₀ hLN hmono D
    exact hfloor.trans hp
  have hrect := Complex.mem_reProdIm.mp hs
  have hrelo : contourLeft 1 N ≤ s.re := hrect.1.1
  have hrehi : s.re ≤ contourRight N := hrect.1.2
  have him : |s.im| ≤ H := abs_le.mpr hrect.2
  have hcut : (q : ℝ) ^ 2 * (3 + 2 * |s.im|) ≤ (M : ℝ) :=
    character_cutoff_le_index D N q hqbound s.im him
  obtain ⟨hz, hb⟩ := LFunction_logderiv_bound_in_strip χ hsq A hA hreal M
    (characterHeightIndex_pos D N) s (hleft.trans hrelo) (hrehi.trans hright) hcut
  refine ⟨hz, hb.trans ?_⟩
  have hpow : logScale (M + 1) ^ 9 ≤ characterLogConstant D ^ 9 * Q ^ 9 :=
    log_characterHeightIndex_pow_le D N
  have h := mul_le_mul_of_nonneg_left hpow hC₁
  dsimp [C, C₁] at *
  nlinarith

#print axioms nonreal_contour_control
end GPY.NonrealContourControl
