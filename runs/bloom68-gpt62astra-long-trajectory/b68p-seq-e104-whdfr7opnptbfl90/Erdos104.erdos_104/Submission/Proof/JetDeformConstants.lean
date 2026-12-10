import Mathlib.RingTheory.Etale.Field

/-! # Using algebraic coefficients with an originally rational derivation -/
namespace Audit104.JetDeform
noncomputable section
variable {k₀ E : Type*} (k : Type*) [Field k₀] [Field k] [Field E]
  [Algebra k₀ k] [Algebra k E] [Algebra k₀ E] [IsScalarTower k₀ k E] [Algebra.IsSeparable k₀ k]

/-- A separable algebraic coefficient field is stationary, even with values
in an ambient field much larger than the coordinate field. -/
theorem kills_algebraic_constants (D : Derivation k₀ E E) (a : k) : D (algebraMap k E a) = 0 := by
  have := Algebra.FormallyUnramified.of_isSeparable k₀ k
  have : Subsingleton (Derivation k₀ k E) :=
    (KaehlerDifferential.linearMapEquivDerivation k₀ k).surjective.subsingleton
  exact Derivation.congr_fun (Subsingleton.elim (D.compAlgebraMap k) 0) a

/-- For example a `ℚ`-derivation on `ℂ`, used unchanged on equations over
an embedded algebraic closure of `ℚ`. -/
def overAlgebraicConstants (D : Derivation k₀ E E) : Derivation k E E where
  toFun := D
  map_add' := D.map_add
  map_smul' c a := by simp [Algebra.smul_def,D.leibniz,smul_eq_mul,kills_algebraic_constants k]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

@[simp] theorem overAlgebraicConstants_apply (D : Derivation k₀ E E) (x : E) :
    overAlgebraicConstants k D x = D x := rfl
end
end Audit104.JetDeform
