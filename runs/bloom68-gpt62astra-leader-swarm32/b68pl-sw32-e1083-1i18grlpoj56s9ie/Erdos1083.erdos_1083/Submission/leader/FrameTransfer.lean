import Submission.PolynomialFrameDerivation

/-!
# Renaming variables in a polynomial frame derivation

Renaming a coordinate transports its velocity polynomial by the same renaming and leaves the
coefficient-field derivation unchanged.
-/

namespace Erdos1083.FrameDerivation

open MvPolynomial

variable {k K σ τ : Type*} [Field k] [Field K] [Algebra k K]

/-- A lifted frame derivation commutes with any equivalence of coordinate types. -/
theorem rename_lift (e : σ ≃ τ) (d : Derivation k K K) (v : σ → MvPolynomial σ K)
    (f : MvPolynomial σ K) :
    renameEquiv K e (lift d v f) =
      lift d (fun j => renameEquiv K e (v (e.symm j))) (renameEquiv K e f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [lift_C, renameEquiv_apply, rename_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX : renameEquiv K e (X i) = X (e i) := rename_X e i
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hX, lift_X,
      e.symm_apply_apply, hp]

end Erdos1083.FrameDerivation
