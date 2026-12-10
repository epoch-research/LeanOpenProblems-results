import Submission.E101.Additive.PivotRankPoly
import Submission.E101.Additive.PivotAxisCert
import Submission.E101.Additive.PivotMinors

/-! Simultaneous exact rank lower bounds on the real locus, for every
`λ ≠ 0,1`, with no algebraicity hypothesis. -/
noncomputable section
namespace E101.Terminal.Pivot
open MvPolynomial Check Role

def packetCert : (r : Role) → Cert (2*r.count) 21 20
  | A => certA | B => certB | Role.C => certC | D => certD

theorem validPacket (r : Role) : Valid (packet r) (packetCert r) := by
  cases r
  exacts [validA,validB,validC,validD]

/-- Variables 0,…,4 are the common steps; 5 and 6 are the two starts. -/
def goodPoly (z : ℝ) : Free := X 3 * minorPoly z axis axisCert *
  (∏ r, minorPoly z (packet r) (packetCert r)) * ∏ r, ∏ i, ∏ j, sep z r i j

theorem goodPoly_ne {z : ℝ} (hz : z ≠ 0) (h1 : z ≠ 1) : goodPoly z ≠ 0 := by
  unfold goodPoly
  simp only [mul_ne_zero_iff,Finset.prod_ne_zero_iff,Finset.mem_univ,true_implies]
  exact ⟨⟨⟨X_ne_zero _,proper_minor hz h1 validAxis⟩,fun r => proper_minor hz h1 (validPacket r)⟩,
    proper_sep hz h1⟩

theorem regular_of_generic {z : ℝ} (hz : z ≠ 0) (h1 : z ≠ 1) {v : Fin 7 → ℝ}
    (h : eval v (goodPoly z) ≠ 0) : Regular (coords z v) := by
  simp only [goodPoly,map_mul,map_prod,eval_X,mul_ne_zero_iff,Finset.prod_ne_zero_iff,
    Finset.mem_univ,true_implies] at h
  refine ⟨hz,h1,h.1.1.1,?_,rank_at_minor h.1.1.2,fun r => rank_at_minor (h.1.2 r)⟩
  intro r i j e
  by_contra n
  have H := h.2 r i j; rw [sep,if_neg n,eval_recipe,Point.ev_sub] at H
  exact H (sub_eq_zero.mpr e)

end E101.Terminal.Pivot
