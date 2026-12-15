import Submission.GPY.SiegelExceptional
import Submission.GPY.RealValueReduction

/-!
# Siegel lower bound for real primitive character values

A positive smoothed Perron argument gives a uniform power-law bound in either
of two cases.  If no real zero occurs in a fixed interval immediately below
one, the two-factor series suffices.  Otherwise, one fixed real zero is used
in the nonnegative four-factor series, while its fixed conductor is handled
by a finite minimum.  The resulting constant is ineffective, as in the
classical Siegel theorem, but the proof uses no additional axioms.
-/

open Complex Real Filter Finset Set MeasureTheory
open scoped ComplexOrder Topology BigOperators
set_option maxHeartbeats 20000000
namespace GPY.SiegelRealValue
open GPY.SiegelExceptional GPY.SiegelNoZero GPY.RealValueReduction GPY.VaughanReduction

/-- Siegel's arbitrary-exponent lower bound for primitive real characters. -/
theorem siegelRealLValue : SiegelRealLValue := by
  intro ε hε
  let δ : ℝ := min (1 / 16) (ε / 256)
  let β : ℝ := 1 - δ
  have hδ : 0 < δ := by dsimp [δ]; exact lt_min (by norm_num) (by linarith)
  have hδsmall : δ ≤ 1 / 16 := min_le_left _ _
  have hδε : δ ≤ ε / 256 := min_le_right _ _
  have hβlo : 7 / 8 < β := by dsimp [β]; linarith
  have hβhi : β < 1 := by dsimp [β]; linarith
  have hclose : 64 * (1 - β) ≤ ε / 2 := by dsimp [β]; linarith
  by_cases hglobal : ∀ (q : ℕ) [NeZero q], 2 ≤ q →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ^ 2 = 1 →
        ∀ t ∈ Set.Icc β 1, χ.LFunction (t : ℂ) ≠ 0
  · exact uniform_lower_of_no_real_zero β ε hβlo hβhi (by linarith) hglobal
  · push_neg at hglobal
    obtain ⟨q, hq0, hq, χ, hprim, hsq, t, ⟨htlo, hthi⟩, hzero⟩ := hglobal
    letI : NeZero q := hq0
    have hχne : χ ≠ 1 := primitive_ne_one χ hprim (by omega)
    have htlt : t < 1 := by
      by_contra h
      have htone : t = 1 := le_antisymm hthi (le_of_not_gt h)
      have hn := DirichletCharacter.LFunction_apply_one_ne_zero hχne
      apply hn
      simpa [htone] using hzero
    have htlo' : 7 / 8 < t := hβlo.trans_le htlo
    have htclose : 64 * (1 - t) ≤ ε / 2 := by linarith
    exact uniform_lower_of_real_zero hq χ hprim hsq t ε htlo' htlt hzero hε htclose

#print axioms siegelRealLValue
end GPY.SiegelRealValue
