import Submission.CtQuot

/-! Charge only to the actual loss of order, including the surviving collapsed label. -/
namespace EG.Ct.Board
open Finset SimpleGraph
noncomputable section
variable {V : Type} [Fintype V] (Z : Ct.Board V)

theorem saving {s : ℝ} (hM : 0 ≤ Z.M) (hs : 10^6 ≤ s) (hsb : s ≤ Z.B.card)
    (hu : 10^6 * (10*(Z.B.card : ℝ)/s+10) * (Z.M+s) ≤ s^2)
    (hp : (Z.P.card : ℝ)*s ≤ 64*Z.M) :
    Fintype.card Z.Lab < Fintype.card V ∧ Z.B.card ≤ 2*(Fintype.card V-Fintype.card Z.Lab) := by
  have hs' : 0 < s := by linarith only [hs]
  have hl : 1 ≤ 10*(Z.B.card : ℝ)/s+10 := by
    have : 0 ≤ 10*(Z.B.card : ℝ)/s := by positivity
    linarith
  have hM' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 10^6))
    (add_nonneg hM hs'.le)
  have hsmall : 4*(Z.P.card : ℝ) ≤ s := by
    apply le_of_mul_le_mul_right _ hs'; nlinarith only [hu,hM',hp,hM,hs'.le]
  have hhalf : 2*(Z.P.card+1) ≤ Z.B.card := by exact_mod_cast
    (show 2*((Z.P.card : ℝ)+1) ≤ Z.B.card by linarith only [hsb,hsmall,hs])
  rw [Z.card_lab]; have := card_le_univ Z.B; omega
end
end EG.Ct.Board
