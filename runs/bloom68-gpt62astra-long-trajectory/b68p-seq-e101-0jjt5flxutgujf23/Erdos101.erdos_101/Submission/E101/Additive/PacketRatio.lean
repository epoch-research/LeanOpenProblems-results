import Submission.E101.Additive.TerminalSignals

/-! Produce the simple integral root witness from the algebraic scalar itself. -/
noncomputable section
namespace E101.Terminal.Packet
open Polynomial

theorem simple_root {z : ℝ} (alg : IsIntegral ℚ z) :
    ∃ P : ℤ[X], P.eval₂ (Int.castRingHom ℝ) z = 0 ∧ P.derivative.eval₂ (Int.castRingHom ℝ) z ≠ 0 := by
  let m := minpoly ℚ z
  have root : aeval z m = 0 := minpoly.aeval ℚ z
  have simple : aeval z m.derivative ≠ 0 := (minpoly.irreducible alg).separable.aeval_derivative_ne_zero root
  let P := IsLocalization.integerNormalization (nonZeroDivisors ℤ) m
  obtain ⟨b,hb,(he : P.map (algebraMap ℤ ℚ) = b • m)⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) m
  refine ⟨P,IsLocalization.integerNormalization_aeval_eq_zero _ m root,?_⟩
  change aeval z P.derivative ≠ 0
  rw [← aeval_map_algebraMap ℚ,← derivative_map,he,derivative_smul,map_zsmul,zsmul_eq_mul]
  exact mul_ne_zero (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hb)) simple

end E101.Terminal.Packet
