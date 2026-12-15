import Submission.RankTwo.Sharp.TutteCount

/-!
# Sharp bound when both graph parameters are at most `d`

The Tutte argument handles a vertex set of size at least `2d+2`.  On at
most `2d+1` vertices the degree sum alone is already at most the sharp
bound.  This theorem assumes a finite vertex type; a later wrapper removes
that assumption for an arbitrary finite edge family.
-/

namespace Erdos20SharpRankTwo

open Finset Set Erdos20FiniteLemma Erdos20RankTwoAll

/-- Chvátal–Hanson for finite graphs with both degree and matching bound `d`. -/
theorem graph_card_le_chvatal_finite {α : Type} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α)) (d : ℕ) (hd : 1 ≤ d)
    (hF : ∀ A ∈ F, A.card = 2)
    (hdegree : ∀ x : α, (F.filter (fun A => x ∈ A)).card ≤ d)
    (hmatching : ∀ P ⊆ F, DisjointPacking P → P.card ≤ d) :
    F.card ≤ chvatalHansonExpr d := by
  classical
  by_cases hn : 2 * d + 2 ≤ Fintype.card α
  · have h := graph_card_le_sharp_of_many_vertices F d d hd hF hdegree hmatching hn
    simpa [chvatalHansonExpr, pow_two] using h
  · have hnsmall : Fintype.card α ≤ 2 * d + 1 := by omega
    have hdeg := (edgesIn_bounds F Finset.univ d hF hdegree).1
    have hdeg' : 2 * F.card ≤ (2 * d + 1) * d := by
      have h := Nat.mul_le_mul_right d hnsmall
      simpa [edgesIn] using hdeg.trans h
    have hdhalf : d ≤ 2 * (d / 2) + 1 := by omega
    have hsmall : F.card ≤ d * d + d / 2 := by nlinarith
    have hk : 0 < (d + 1) / 2 := by omega
    have hkd : (d + 1) / 2 ≤ d := by omega
    have hq : 1 ≤ d / ((d + 1) / 2) := (Nat.le_div_iff_mul_le hk).mpr (by omega)
    have hprod : d / 2 ≤ (d / 2) * (d / ((d + 1) / 2)) := by nlinarith
    simp only [chvatalHansonExpr, pow_two]
    omega

end Erdos20SharpRankTwo
