import Submission.Lower.Random.Edges
import Submission.Lower.Random.SchwartzZippel

/-! # Dense coefficients outside the exceptional polynomial -/

noncomputable section

namespace Submission.Lower.Random

open Erdos571.Rooted MvPolynomial
open Submission.Lower.Generic Submission.Lower.FiniteField

open Classical in
/-- Over every sufficiently large finite characteristic-two field, a nonzero
coefficient polynomial can be avoided while retaining half the expected number
of edges. Only `a ≤ b`, not `a < b`, is required. -/
theorem exists_dense_coeff (F : Graph) (hb : 0 < F.b) (hab : F.a ≤ F.b)
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (h : MvPolynomial (Coeff F) (ZMod 2)) (hne : h ≠ 0)
    (hqdeg : 2 * h.totalDegree ≤ Fintype.card K) (hqsize : 16 ≤ Fintype.card K) :
    ∃ coeff : Coeff F → K, aeval coeff h ≠ 0 ∧
      (Fintype.card K : ℝ) ^ (2 * F.b - F.a) / 2 ≤
        ((graph F coeff).edgeFinset.card : ℝ) := by
  classical
  let μ : ℝ := (Fintype.card K : ℝ) ^ (2 * F.b - F.a)
  let bad := Finset.univ.filter fun c : Coeff F → K => aeval c h = 0
  have hqone : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast (by omega : 1 ≤ Fintype.card K)
  have hqμ : (Fintype.card K : ℝ) ≤ μ := by
    simpa only [pow_one] using pow_le_pow_right₀ hqone (by omega : 1 ≤ 2 * F.b - F.a)
  have hμ : 8 < μ := by
    have hq : (16 : ℝ) ≤ Fintype.card K := by exact_mod_cast hqsize
    linarith
  obtain ⟨c, hc, he⟩ := exists_large_off_bad
    (fun c : Coeff F → K => ((graph F c).edgeFinset.card : ℝ)) bad μ hμ
    (by simpa only [bad] using card_aeval_zeros_le_half (K := K) h hne hqdeg)
    (variance_edgeCount F (K := K) hb (by omega))
  exact ⟨c, by simpa [bad] using hc, he⟩

end Submission.Lower.Random
