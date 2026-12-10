import Submission.PrimitiveCompletion
import Submission.PrimitiveSmith

/-! Primitive affine perturbations of full-column-rank integer matrices.
Smith coordinates make the shifted family have a unimodular square completion;
Cramer's rule then gives equality with the full integer kernel of the cofactors. -/
namespace ErdosFlow

open Matrix

/-- The shift with a one immediately below every diagonal position. -/
def primitiveShift (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℤ :=
  fun i j => if i = j.succ then 1 else 0

/-- The model square completion is unit upper triangular for every integer `t`. -/
theorem det_primitive_model {n : ℕ} (a : Fin n → ℤ) (t : ℤ) :
    (primitiveCompletion (Pi.single 0 1) (t • primitiveDiagonal a + primitiveShift n)).det = 1 := by
  let M := primitiveCompletion (Pi.single 0 1) (t • primitiveDiagonal a + primitiveShift n)
  have htri : M.IsUpperTriangular := by
    intro i k hki
    revert hki
    refine Fin.cases ?_ (fun j => ?_) k
    · intro h
      have hi : i ≠ 0 := ne_of_gt h
      simp [M, hi]
    · intro h
      have hi : i ≠ j.succ := ne_of_gt h
      have hi' : i ≠ j.castSucc := by
        intro heq
        have hh := Fin.lt_def.mp h
        rw [heq] at hh
        simp at hh
      simp [M, primitiveDiagonal, primitiveShift, hi, hi']
  change M.det = 1
  rw [Matrix.det_of_isUpperTriangular htri]
  apply Finset.prod_eq_one
  intro i hi
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [M]
  · have hne : j.succ ≠ j.castSucc := by
      intro h
      have hh := congrArg Fin.val h
      simp at hh
    simp [M, primitiveDiagonal, primitiveShift, hne]

/-- Multiplication on the left commutes with adjoining a column. -/
theorem mul_primitiveCompletion {n : ℕ}
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (w : Fin (n + 1) → ℤ) (P : Matrix (Fin (n + 1)) (Fin n) ℤ) :
    U * primitiveCompletion w P = primitiveCompletion (U.mulVec w) (U * P) := by
  ext i k
  refine Fin.cases ?_ (fun j => ?_) k <;> rfl

/-- Extend a domain change of coordinates by the identity on the adjoined column. -/
def primitiveColumnExtension {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  fun i => Fin.cases (motive := fun _ => Fin (n + 1) → ℤ)
    (Pi.single 0 1) (fun j => Fin.cons 0 (V j)) i

/-- Multiplication by the extended domain change leaves the first column fixed. -/
theorem primitiveCompletion_mul_extension {n : ℕ}
    (w : Fin (n + 1) → ℤ) (P : Matrix (Fin (n + 1)) (Fin n) ℤ)
    (V : Matrix (Fin n) (Fin n) ℤ) :
    primitiveCompletion w P * primitiveColumnExtension V = primitiveCompletion w (P * V) := by
  ext i k
  refine Fin.cases ?_ (fun j => ?_) k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, primitiveColumnExtension]

/-- A fixed integer perturbation has a unimodular square completion at every
integer parameter. This is stronger than primitivity of its normal vector. -/
theorem exists_unimodular_primitive_completion {n : ℕ}
    (C : Matrix (Fin (n + 1)) (Fin n) ℤ) (hC : Function.Injective C.mulVec) :
    ∃ (F : Matrix (Fin (n + 1)) (Fin n) ℤ) (w : Fin (n + 1) → ℤ),
      ∀ t : ℤ, IsUnit (primitiveCompletion w (perturb C F t)).det := by
  obtain ⟨U, V, a, hU, hV, hdiag⟩ := exists_primitive_smith_matrices C hC
  let F := U⁻¹ * primitiveShift n * V⁻¹
  let w := U⁻¹.mulVec (Pi.single 0 1)
  have hw : U.mulVec w = Pi.single 0 1 := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv U hU, Matrix.one_mulVec]
  have hF : U * F * V = primitiveShift n := by
    dsimp [F]
    rw [← Matrix.mul_assoc U (U⁻¹ * primitiveShift n) V⁻¹,
      Matrix.mul_nonsing_inv_cancel_left U (primitiveShift n) hU,
      Matrix.nonsing_inv_mul_cancel_right V (primitiveShift n) hV]
  refine ⟨F, w, fun t => ?_⟩
  have hmodel : U * perturb C F t * V = t • primitiveDiagonal a + primitiveShift n := by
    simp only [perturb, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hdiag, hF]
  have hcompletion :
      U * primitiveCompletion w (perturb C F t) * primitiveColumnExtension V =
        primitiveCompletion (Pi.single 0 1) (t • primitiveDiagonal a + primitiveShift n) := by
    rw [mul_primitiveCompletion, primitiveCompletion_mul_extension, hw, hmodel]
  have hdet := congrArg Matrix.det hcompletion
  rw [Matrix.det_mul, Matrix.det_mul, det_primitive_model] at hdet
  have hu : IsUnit (U.det * (primitiveCompletion w (perturb C F t)).det *
      (primitiveColumnExtension V).det) := by
    rw [hdet]
    exact isUnit_one
  exact (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hu).1).2

/-- Every injective rectangular integer matrix has an affine perturbation whose
columns generate exactly the full integer kernel of its signed maximal minors. -/
theorem exists_primitive_perturbation_of_injective {n : ℕ}
    (C : Matrix (Fin (n + 1)) (Fin n) ℤ) (hC : Function.Injective C.mulVec) :
    ∃ F : Matrix (Fin (n + 1)) (Fin n) ℤ, ∀ t : ℤ, ∀ v : Fin (n + 1) → ℤ,
      (∑ i, normal (perturb C F t) i * v i) = 0 →
        ∃ z : Fin n → ℤ, (perturb C F t).mulVec z = v := by
  obtain ⟨F, w, hw⟩ := exists_unimodular_primitive_completion C hC
  exact ⟨F, fun t v hv =>
    kernel_eq_range_of_unimodular_completion (perturb C F t) w (hw t) v hv⟩

set_option linter.unusedVariables false in
/-- Primitive approximation in the interface used by the flow construction.
There is no lattice-index loss: the conclusion covers every integer vector in
the kernel, for every integer value of the parameter, including zero and negatives. -/
theorem exists_primitive_perturbation {n : ℕ} (hn : 0 < n)
    (C : Matrix (Fin (n + 1)) (Fin n) ℤ) (hC : (lowerBlock C).det ≠ 0) :
    ∃ F : Matrix (Fin (n + 1)) (Fin n) ℤ, ∀ t : ℤ, ∀ v : Fin (n + 1) → ℤ,
      (∑ i, normal (perturb C F t) i * v i) = 0 →
        ∃ z : Fin n → ℤ, (perturb C F t).mulVec z = v := by
  exact exists_primitive_perturbation_of_injective C (primitive_mulVec_injective C hC)

end ErdosFlow
