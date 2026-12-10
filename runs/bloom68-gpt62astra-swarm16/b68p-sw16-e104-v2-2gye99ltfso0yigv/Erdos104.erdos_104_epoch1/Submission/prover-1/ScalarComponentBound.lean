import Submission.ScalarRows
import Submission.AltSign
noncomputable section
namespace Erdos104.ScalarRows
open ScalarJet ScalarThom ScalarPacketRanks MvPolynomial
attribute [local instance low] Classical.propDecidable
def C (D : ℕ) := (12*D+17)^(2+2*(D+1))
theorem component_bound (D : ℕ) : ComponentBound D (C D) := by
  intro G hd A
  have h := AltSign.image_bound (polys G D) D
    (fun j => (totalDegree_jet G j.1 j.2.val).trans hd) A
  change (A.image (region G D)).card ≤ (12*D+17)^(Fintype.card Axis + Fintype.card (Tests D)) at h
  simpa only [Tests,Fintype.card_prod,Fintype.card_fin,C] using h
theorem dense_or_small_unconditional {M : Type*} (H : MvPolynomial (Fin 3) ℂ) (hnz : H ≠ 0)
    {D q n J : ℕ} (hd : H.totalDegree ≤ D) (E : Finset M) (a b c : M → ℝ)
    (ha : (E.image a).card ≤ n) (hb : (E.image b).card ≤ n) (hc : (E.image c).card ≤ n)
    (hab : PairCap E a b q) (hac : PairCap E a c q)
    (eqn : ∀ e ∈ E, eval ![(c e:ℂ),(b e:ℂ),(a e:ℂ)] H = 0) (dense : n^2 ≤ J*E.card) :
    n ≤ 6*D*q*J ∨ ∃ (T : Finset M) (rev : Bool), Rows E T a b c n rev ∧ n^2 ≤ (4*C D*q*J)*T.card :=
  dense_or_small H hnz hd (component_bound D) E a b c ha hb hc hab hac eqn dense
end Erdos104.ScalarRows
