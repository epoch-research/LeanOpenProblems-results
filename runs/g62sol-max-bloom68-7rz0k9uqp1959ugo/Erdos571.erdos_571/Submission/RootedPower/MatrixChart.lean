import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Localization.Away.Basic

/-! Full row rank supplies a pivot minor; the solved coefficients specialize
correctly when that minor stays nonzero. -/

namespace Erdos571Rooted

open Matrix Function
open scoped Matrix

variable {K row col : Type*} [Field K] [Fintype row] [Fintype col]

/-- Column selection for the full row-rank charts. -/
theorem exists_pivot_minor [DecidableEq row] (B : Matrix row col K)
    (hB : Function.Surjective B.mulVec) :
    ∃ I : row ↪ col, (B.submatrix id I).det ≠ 0 := by
  classical
  obtain ⟨κ, f, hf, hspan, hind⟩ := exists_linearIndependent' K B.col
  let _ : Fintype κ := Fintype.ofInjective f hf
  have ht : Submodule.span K (Set.range (B.col ∘ f)) = ⊤ := by
    rw [hspan, ← Matrix.range_mulVecLin]
    exact LinearMap.range_eq_top.mpr hB
  have hcard : Fintype.card κ = Fintype.card row := by
    rw [← finrank_span_eq_card hind, ht, finrank_top]
    simp
  let i : row ≃ κ := Fintype.equivOfCardEq hcard.symm
  let I : row ↪ col := i.toEmbedding.trans ⟨f, hf⟩
  refine ⟨I, ?_⟩
  have hs : Submodule.span K (Set.range (B.submatrix id I).col) = ⊤ := by
    change Submodule.span K (Set.range ((B.col ∘ f) ∘ i)) = ⊤
    rw [Set.range_comp, i.range_eq_univ, Set.image_univ, ht]
  have honto : Function.Surjective (B.submatrix id I).mulVec := by
    have h : LinearMap.range (B.submatrix id I).mulVecLin = ⊤ :=
      (Matrix.range_mulVecLin _).trans hs
    exact LinearMap.range_eq_top.mp h
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp honto))

section Solve

variable {R : Type*} [CommRing R] [DecidableEq row]

/-- The Cramer expressions on the open set where the pivot determinant is a unit. -/
noncomputable def cramerChart (B : Matrix row row R) (y : row → R) (i : row) :
    Localization.Away B.det :=
  algebraMap R _ (B.cramer y i) * IsLocalization.Away.invSelf B.det

/-- Any solution after specialization is the specialization of the Cramer chart. -/
theorem eval_cramerChart (B : Matrix row row R) (y : row → R) (f : R →+* K)
    (hdet : f B.det ≠ 0) (v : row → K) (hv : (B.map f) *ᵥ v = f ∘ y) (i : row) :
    IsLocalization.Away.lift B.det (isUnit_iff_ne_zero.mpr hdet) (cramerChart B y i) = v i := by
  let g : Localization.Away B.det →+* K :=
    IsLocalization.Away.lift B.det (isUnit_iff_ne_zero.mpr hdet)
  let z := g (IsLocalization.Away.invSelf (S := Localization.Away B.det) B.det)
  have hinv : f B.det * z = 1 := by
    simpa only [map_mul, IsLocalization.Away.lift_eq, map_one, z, g] using
      congrArg g (IsLocalization.Away.mul_invSelf (S := Localization.Away B.det) B.det)
  have hmap : (B.map f) *ᵥ (f ∘ B.cramer y) = f B.det • (f ∘ y) := by
    funext k
    change ((B.map f) *ᵥ (f ∘ B.cramer y)) k = f B.det * f (y k)
    rw [← f.map_mulVec, Matrix.mulVec_cramer]
    simp
  let v' : row → K := z • (f ∘ B.cramer y)
  have hv' : (B.map f) *ᵥ v' = f ∘ y := by
    change (B.map f) *ᵥ (z • (f ∘ B.cramer y)) = _
    rw [mulVec_smul, hmap, smul_smul, mul_comm z, hinv, one_smul]
  have heq : v' = v := by
    have hdet' : (B.map f).det ≠ 0 := by
      change (f.mapMatrix B).det ≠ 0
      rwa [← RingHom.map_det]
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet'))
    exact hinj (hv'.trans hv.symm)
  rw [← heq]
  simp [cramerChart, v', z, g, mul_comm]

end Solve

end Erdos571Rooted
