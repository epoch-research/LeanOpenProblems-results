import Submission.TokenMoments
import Submission.TokenMacroBridge
import Submission.TokenSix
import Submission.TokenRationalFinish

/-! # The finite strictly convex token configuration -/

open TokenLabels TokenMacro Filter
open scoped Topology
namespace TokenFull

private lemma curv_agree (k : ℝ) (l : Color) : TokenMacro.curv k l = TokenMoments.curv k l := by
  fin_cases l <;> rfl

private lemma height_eq (p : TokenMoments.Data) :
    TokenRationalFinish.height (TokenSix.ηf p.k) (TokenSix.lamf p.k p.D) p.d =
      TokenMoments.height p.k p.D p.d := by
  funext j l
  simp only [TokenRationalFinish.height, TokenMoments.height, TokenSix.one_sub_inv_eta,
    TokenSix.two_lam_eta p.k_pos p.k_lt, curv_agree, TokenMoments.corr, TokenMoments.low]

/-- There is a nonempty strictly convex finite family of points, each of which has
four other vertices at a common positive distance. -/
theorem witness : TokenFinish.HasWitness := by
  classical
  obtain ⟨p⟩ := TokenMoments.exists_data
  have hE (j : Token) : (∑ l, TokenMacro.curv p.k l * (p.d j l)^2) = p.k*p.D := by
    simpa only [curv_agree] using p.sum_energy j
  choose X hX hP using fun j ↦ TokenSix.sixStages (D := p.D) p.k_pos p.k_lt (p.d j)
    (p.sum_d j) (hE j) (p.simple j)
  refine TokenRationalFinish.witness (normal p.k) (ratio p.k) (TokenSix.ηf p.k)
    (TokenSix.lamf p.k p.D) (fun e j ↦ X j e) p.d ?_ (ratio_ne _) (fun l ↦ (TokenSix.eta_pos p.k_pos p.k_lt l).ne')
    (TokenSix.profile p.k_pos p.k_lt) (prod_ratio _) hX hP
    (TokenMacroBridge.cross_rat p.k_pos p.k_lt) ?_
  · simp [normal,Complex.mul_re]
  · rw [height_eq]
    exact p.sep

end TokenFull
