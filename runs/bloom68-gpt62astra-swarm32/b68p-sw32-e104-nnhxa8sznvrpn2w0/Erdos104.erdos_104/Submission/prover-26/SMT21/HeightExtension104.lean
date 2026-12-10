import Submission.SMT21.WronskianRoth104
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Pole height in a finite extension of function fields

In a tower `K → F → L` with `L/F` finite, `IsFunctionField.finite_extension` supplies
`L` with the same base field `K`. The unnormalized height `height0` is multiplied by
`[L : F]`. The divisor degree weights places by their residue degrees, so this works
without algebraic closedness, characteristic zero, or an exact constant field.

`sqrtField r` specializes the tower to the extension obtained by adjoining a single square
root of `r`, of degree at most two.
-/

open TauCeti IntermediateField

namespace Erdos104.Wronskian

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Every function algebraic over the base has height zero, including `0` itself. -/
theorem height0_eq_zero_of_isAlgebraic (H : IsFunctionField K F) {f : F}
    (hf : IsAlgebraic K f) : height0 H f = 0 := by
  have hp : poles0 H f = 0 := Finsupp.ext fun P ↦ by
    simp only [poles0_apply, P.ord_eq_zero_of_isAlgebraic hf, neg_zero, max_self,
      Finsupp.zero_apply]
  rw [height0, hp, Divisor.degree_zero]

/-- The height of a transcendental function is the degree over the field it generates. -/
theorem height0_eq_finrank_of_transcendental (H : IsFunctionField K F) {f : F}
    (hf : Transcendental K f) : height0 H f = (Module.finrank K⟮f⟯ F : ℤ) := by
  have hf0 : f ≠ 0 := fun h ↦ hf (h ▸ isAlgebraic_zero)
  unfold height0 poles0 div0
  rw [dif_neg hf0]
  exact Divisor.degree_poles H (Units.mk0 f hf0) hf

section Tower

variable {L : Type*} [Field L] [Algebra K L] [Algebra F L] [IsScalarTower K F L]

/-- Mapping an intermediate field into `L` does not change its scalar action on `L`,
so the tower law computes the degree over its image. -/
private theorem finrank_map_intermediateField (S : IntermediateField K F) :
    Module.finrank (S.map (IsScalarTower.toAlgHom K F L)) L =
      Module.finrank F L * Module.finrank S F := by
  calc
    _ = Module.finrank S L :=
      (Algebra.finrank_eq_of_equiv_equiv (S.equivMap (IsScalarTower.toAlgHom K F L)).toRingEquiv
        (RingEquiv.refl L) rfl).symm
    _ = _ := (Module.finrank_mul_finrank S F L).symm.trans (Nat.mul_comm ..)

variable [FiniteDimensional F L]

/-- Pole height over the same base field scales by the degree of the finite extension. -/
theorem height0_algebraMap (H : IsFunctionField K F) (f : F) :
    height0 (H.finite_extension (E := L)) (algebraMap F L f) =
      (Module.finrank F L : ℤ) * height0 H f := by
  by_cases hf : IsAlgebraic K f
  · have hL := (isAlgebraic_algebraMap_iff (algebraMap F L).injective).2 hf
    rw [height0_eq_zero_of_isAlgebraic H.finite_extension hL, height0_eq_zero_of_isAlgebraic H hf,
      mul_zero]
  · have hL := (transcendental_algebraMap_iff (algebraMap F L).injective).2 hf
    have hmap : (K⟮f⟯).map (IsScalarTower.toAlgHom K F L) = K⟮algebraMap F L f⟯ := by
      rw [adjoin_map, Set.image_singleton, IsScalarTower.toAlgHom_apply]
    rw [height0_eq_finrank_of_transcendental H.finite_extension hL,
      height0_eq_finrank_of_transcendental H hf, ← hmap, finrank_map_intermediateField, Nat.cast_mul]

/-- In particular, passing to a finite extension cannot lower the pole height. -/
theorem height0_le_height0_algebraMap (H : IsFunctionField K F) (f : F) :
    height0 H f ≤ height0 (H.finite_extension (E := L)) (algebraMap F L f) := by
  rw [height0_algebraMap H f]
  apply le_mul_of_one_le_left (height0_nonneg H f)
  exact_mod_cast Nat.succ_le_of_lt (Module.finrank_pos (R := F) (M := L))

end Tower

section SquareRoot

private noncomputable def sqrtInClosure (r : F) : AlgebraicClosure F :=
  (IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) r) zero_lt_two).choose

private theorem sqrtInClosure_sq (r : F) :
    sqrtInClosure r ^ 2 = algebraMap F (AlgebraicClosure F) r :=
  (IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) r) zero_lt_two).choose_spec

/-- Adjoin a chosen square root of `r` to `F`, not to `K`. As an intermediate field of
`AlgebraicClosure F`, it inherits `Algebra K (sqrtField r)` and `IsScalarTower K F (sqrtField r)`. -/
noncomputable abbrev sqrtField (r : F) : IntermediateField F (AlgebraicClosure F) :=
  F⟮sqrtInClosure r⟯

instance sqrtField_finiteDimensional (r : F) : FiniteDimensional F (sqrtField r) :=
  adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (sqrtInClosure r))

/-- A distinguished square root in `sqrtField r`. -/
noncomputable def sqrtFieldRoot (r : F) : sqrtField r := AdjoinSimple.gen F (sqrtInClosure r)

@[simp] theorem sqrtFieldRoot_sq (r : F) :
    sqrtFieldRoot r ^ 2 = algebraMap F (sqrtField r) r :=
  Subtype.ext (sqrtInClosure_sq r)

/-- For a unit radicand the square root can itself be taken to be a unit. -/
theorem exists_sqrtField_unit (r : Fˣ) : ∃ s : (sqrtField (r : F))ˣ,
    s ^ 2 = Units.map (algebraMap F (sqrtField (r : F))).toMonoidHom r := by
  have hs : sqrtFieldRoot (r : F) ≠ 0 := (pow_ne_zero_iff two_ne_zero).1 <| by
    rw [sqrtFieldRoot_sq]
    exact (map_ne_zero _).2 r.ne_zero
  exact ⟨Units.mk0 _ hs, Units.ext (sqrtFieldRoot_sq (r : F))⟩

open Polynomial in
/-- The extension is at most quadratic; it need not be quadratic if `r` was a square. -/
theorem finrank_sqrtField_le_two (r : F) : Module.finrank F (sqrtField r) ≤ 2 := by
  rw [sqrtField, adjoin.finrank (Algebra.IsIntegral.isIntegral (sqrtInClosure r))]
  calc
    _ ≤ (X ^ 2 - C r).natDegree := natDegree_le_natDegree
      (minpoly.min F _ (monic_X_pow_sub_C r two_ne_zero) (by simp [sqrtInClosure_sq]))
    _ = 2 := natDegree_X_pow_sub_C

/-- The square-root extension is still a function field over the original base field. -/
theorem isFunctionField_sqrtField (H : IsFunctionField K F) (r : F) :
    IsFunctionField K (sqrtField r) := H.finite_extension

end SquareRoot

end Erdos104.Wronskian
