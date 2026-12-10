import Submission.Proof.StratDiffRank
import Submission.Proof.StratTemplate

/-! .                                                                    

                                                                                 
                                                                               
                                                                                     
-/

namespace Erdos1083.Strat.Block
open MvPolynomial Module
noncomputable section

variable {N C K A : Type*} [CommRing C] [Field K] [Field A] [Algebra K A]

/-- .                                                                                   -/
theorem ValidAt.det_evalJacobian_ne_zero {b : Block N C} {p : N → A} {c : C →+* K}
    (h : b.ValidAt ((aeval p).toRingHom.comp (MvPolynomial.map c))) :
    ((evalJacobian p (fun i => MvPolynomial.map c (b.eqn i))).submatrix id b.col).det ≠ 0 := by
  let Φ := (aeval p).toRingHom.comp (MvPolynomial.map c)
  have he : Φ.mapMatrix b.jac =
      (evalJacobian p (fun i => MvPolynomial.map c (b.eqn i))).submatrix id b.col := by
    ext i j
    change aeval p (MvPolynomial.map c (pderiv (b.col j) (b.eqn i))) =
      aeval p (pderiv (b.col j) (MvPolynomial.map c (b.eqn i)))
    rw [pderiv_map]
  rw [← he, ← RingHom.map_det]; exact h.2

variable [Fintype N]

/-- .                                                                        -/
theorem ValidAt.finrank_tangent_add_eq {b : Block N C} {p : N → A} {c : C →+* K}
    (h : b.ValidAt ((aeval p).toRingHom.comp (MvPolynomial.map c))) :
    finrank A (equationTangent p (fun i => MvPolynomial.map c (b.eqn i))) + b.k = Fintype.card N := by
  simpa using finrank_tangent_add_eq_of_minor b.col h.det_evalJacobian_ne_zero

/-- .                                                                            -/
theorem ValidAt.trdeg_le [CharZero A] {b : Block N C} {p : N → A} {c : C →+* K}
    (h : b.ValidAt ((aeval p).toRingHom.comp (MvPolynomial.map c))) :
    Algebra.trdeg K (PointField K p) ≤ ((Fintype.card N - b.k : ℕ) : Cardinal) := by
  simpa using trdeg_le_card_sub_minor (f := fun i => MvPolynomial.map c (b.eqn i)) h.1
    id b.col h.det_evalJacobian_ne_zero

end
end Erdos1083.Strat.Block
