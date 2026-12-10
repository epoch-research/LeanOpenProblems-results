import Mathlib

/-! # Full-rank pivot charts for repeated linear systems

The pivot does not depend on the equation index (`a` in the application).
An auxiliary variable set to the reciprocal of a *single* determinant suffices.
-/

namespace BC
open MvPolynomial Matrix Module
open scoped Matrix

/-- A surjective evaluation matrix has an invertible column minor, at the
actual field point in question (not merely in a fraction field). -/
theorem exists_pivot {E M K : Type} [Fintype E] [Fintype M] [DecidableEq E] [Field K]
    (A : Matrix E M K) (hs : Function.Surjective A.mulVec) :
    ∃ u : E ↪ M, (A.submatrix id u).det ≠ 0 := by
  classical
  have top : Submodule.span K (Set.range A.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top]; exact hs
  obtain ⟨T, f, hf, ht, hlin⟩ := exists_linearIndependent' K A.col
  let : Fintype T := Fintype.ofInjective f hf
  let B : Basis T K (E → K) := Basis.mk hlin (by rw [ht, top])
  let e : E ≃ T := Fintype.equivOfCardEq (by rw [← Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card])
  let u : E ↪ M := ⟨f ∘ e, hf.comp e.injective⟩
  exact ⟨u, Matrix.nonsingular_iff_det_ne_zero.mp (.of_linearIndependent_col (hlin.comp e e.injective))⟩

/-- Polynomial formula for the pivot part of a solution; `uinv` is a free
variable when forming the chart, set to `det⁻¹` only on actual field points. -/
noncomputable def solvePivot {E R : Type*} [Fintype E] [DecidableEq E] [CommRing R]
    (uinv : R) (A : Matrix E E R) (y : E → R) : E → R := uinv • (A.adjugate *ᵥ y)

theorem solvePivot_spec {E K : Type*} [Fintype E] [DecidableEq E] [Field K]
    (A : Matrix E E K) (x : E → K) (hA : A.det ≠ 0) :
    solvePivot A.det⁻¹ A (A *ᵥ x) = x := by
  simp [solvePivot, mulVec_mulVec, adjugate_mul, smul_mulVec, smul_smul, hA]

theorem solvePivot_map {E R S : Type*} [Fintype E] [DecidableEq E] [CommRing R] [CommRing S]
    (g : R →+* S) (uinv : R) (A : Matrix E E R) (y : E → R) (e : E) :
    g (solvePivot uinv A y e) = solvePivot (g uinv) (g.mapMatrix A) (g ∘ y) e := by
  simp only [solvePivot, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.map_mulVec, ← RingHom.mapMatrix_apply, RingHom.map_adjugate]

end BC
