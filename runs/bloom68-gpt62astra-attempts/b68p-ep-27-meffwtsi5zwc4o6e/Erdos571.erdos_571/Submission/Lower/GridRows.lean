import Submission.Lower.Base
import Submission.Lower.Interpolation
import Submission.Lower.Minor

/-! The bounded monomial evaluation matrix and its full-rank minors. -/

namespace RootPow571.GridAux
open MvPolynomial
open scoped Classical
noncomputable section

variable {I E : Type} [Fintype I] [Fintype E]

/-- Monomial columns evaluated at each of the row inputs. -/
def evalMatrix {R : Type} [CommRing R] (x : E → I → R) :
    Matrix E (Mon I (Fintype.card E)) R :=
  fun e m ↦ ∏ i, x e i ^ (m i).val

/-- Interpolation uses only monomials occurring among the columns of `evalMatrix`. -/
theorem evalMatrix_surjective {K : Type} [Field K] (x : E → I → K)
    (hx : Function.Injective x) : Function.Surjective (evalMatrix x).mulVec := by
  intro v
  obtain ⟨p, hd, hp⟩ := RootPow571.Algebra.interpolatePoints x hx v
  let tag (a : p.support) : Mon I (Fintype.card E) := fun i ↦ ⟨a.1 i, by
    have h₁ := MvPolynomial.monomial_le_degreeOf i a.2
    have h₂ := p.degreeOf_le_totalDegree i
    omega⟩
  refine ⟨fun m ↦ ∑ a : p.support, if tag a = m then p.coeff a.1 else 0, ?_⟩
  funext e
  change (∑ m, (∏ i, x e i ^ (m i).val) * ∑ a : p.support,
    if tag a = m then p.coeff a.1 else 0) = v e
  rw [← hp e, eval_eq']
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_attach p.support]
  apply Finset.sum_congr rfl
  intro a _
  simp [mul_ite, tag, mul_comm]

/-- Reindex the finite row set for `selectPivot`, then put the minor back in row order. -/
theorem exists_pivot {K : Type} [Field K] (x : E → I → K) (hx : Function.Injective x) :
    ∃ j : E ↪ Mon I (Fintype.card E), ((evalMatrix x).submatrix id j).det ≠ 0 := by
  let A := evalMatrix x
  let u := Fintype.equivFin E
  have hs : Function.Surjective (A.submatrix u.symm id).mulVec := by
    intro b
    obtain ⟨w, hw⟩ := evalMatrix_surjective x hx (b ∘ u)
    refine ⟨w, ?_⟩
    funext i
    change (evalMatrix x).mulVec w (u.symm i) = b i
    rw [hw]; simp
  obtain ⟨q, hq⟩ := RootPow571.Algebra.selectPivot _ hs
  let j := u.toEmbedding.trans q
  refine ⟨j, ?_⟩
  have he : (((A.submatrix u.symm id).submatrix id q).submatrix u u) =
      A.submatrix id j := by
    ext i l
    simp [j, Matrix.submatrix_apply]
  change (A.submatrix id j).det ≠ 0
  rw [← he, Matrix.det_submatrix_equiv_self]
  exact hq

end
end RootPow571.GridAux
