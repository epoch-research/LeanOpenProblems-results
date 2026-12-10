import Submission.Proof.Work.NonmixedClaim22
import Submission.Proof.Work.NegMixed20

/-! .                                                      

                                                                                   
                                                                                     -/

noncomputable section
namespace Erdos1083.NegRootExit13
open NegMixed20 WittChart20 NonmixedClaim22 ZoneChart QuadraticMap

variable {A B : ℕ}

/-- .                                                                                 -/
inductive Exit (hA : 2 ≤ A) (hAB : A ≤ B) (d : ℕ) (i : Input A B) :
    Finset ((Fam A B).Pair i) → Prop
  | red {E} (Z : Data i) (z : Pt ((A+B-1)+1))
      (zeros : ∀ e ∈ E, associated i.A.Q (Z.frame.gradeLift z) (Z.x e.1) = 0) : Exit hA hAB d i E
  | blue {E} (Z : Data i) (P : WittChart20.Poly (A+B-1)) (proper : P ≠ 0)
      (degree : P.totalDegree ≤ d) (zeros : ∀ e ∈ E, MvPolynomial.eval (Z.loc e.2) P = 0) : Exit hA hAB d i E
  | scene (Z : Data i) {N : Type} [Fintype N] (T : Finset ((Fam A B).Pair i)) (eligible : T ⊆ (Fam A B).flags i)
      (R : Routing N i.A.Q hA hAB T (fun e ↦ Z.x e.1) (fun e ↦ Z.y e.2))
      (key : N × ChartKey A) : Exit hA hAB d i (R.piece key)

end Erdos1083.NegRootExit13
