import FormalConjecturesUtil

/-!
# Primitive integral affine matrix pencils

After an integral change of basis the first column of a rectangular matrix
is supported in coordinate zero. Prepending the first standard basis vector
then leaves a determinant in one fewer dimension.
-/

namespace Erdos1Aux

/-- Prepend `v` as column zero of `M`. -/
def augment {d : ℕ} {R : Type*} (v : Fin (d + 1) → R)
    (M : Matrix (Fin (d + 1)) (Fin d) R) : Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  Matrix.of fun i => Fin.cons (v i) (M i)

@[simp] theorem augment_zero {d : ℕ} {R : Type*} (v : Fin (d + 1) → R)
    (M : Matrix (Fin (d + 1)) (Fin d) R) (i : Fin (d + 1)) :
    augment v M i 0 = v i := by simp [augment]

@[simp] theorem augment_succ {d : ℕ} {R : Type*} (v : Fin (d + 1) → R)
    (M : Matrix (Fin (d + 1)) (Fin d) R) (i : Fin (d + 1)) (j : Fin d) :
    augment v M i j.succ = M i j := by simp [augment]

private theorem mul_augment {d : ℕ} {R : Type*} [Semiring R]
    (T : Matrix (Fin (d + 1)) (Fin (d + 1)) R) (v : Fin (d + 1) → R)
    (M : Matrix (Fin (d + 1)) (Fin d) R) :
    T * augment v M = augment (T.mulVec v) (T * M) := by
  ext i j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · simp [Matrix.mul_apply]

private theorem det_augment_head {d : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (d + 1)) (Fin d) R) :
    (augment (Fin.cons (1 : R) (0 : Fin d → R)) M).det = (M.submatrix Fin.succ id).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp
  rfl

/-- In a suitable integral basis a prescribed vector is supported in coordinate zero. -/
private theorem exists_axis_basis {n : ℕ} (v : Fin (n + 1) → ℤ) :
    ∃ B : Module.Basis (Fin (n + 1)) ℤ (Fin (n + 1) → ℤ),
      ∀ i : Fin n, B.repr v i.succ = 0 := by
  classical
  let N := Submodule.span ℤ ({v} : Set (Fin (n + 1) → ℤ))
  obtain ⟨k, S⟩ := N.smithNormalForm (Pi.basisFun ℤ _)
  have hdim : Module.finrank ℤ N ≤ 1 := finrank_span_le_card ({v} : Set (Fin (n + 1) → ℤ))
  have hk : k ≤ 1 := by
    simpa only [Module.finrank_eq_card_basis S.bN, Fintype.card_fin] using hdim
  obtain ⟨t, ht⟩ : ∃ t : Fin (n + 1), ∀ j : Fin k, S.f j = t := by
    cases k with
    | zero => exact ⟨0, fun j => Fin.elim0 j⟩
    | succ k =>
      exact ⟨S.f 0, fun j => congrArg S.f (Fin.ext (by omega))⟩
  let e : Equiv.Perm (Fin (n + 1)) := Equiv.swap t 0
  refine ⟨S.bM.reindex e, fun i => ?_⟩
  rw [Module.Basis.repr_reindex_apply]
  apply S.repr_eq_zero_of_notMem_range ⟨v, Submodule.mem_span_singleton_self v⟩
  rintro ⟨j, hj⟩
  have h := congrArg e hj
  rw [ht, Equiv.apply_symm_apply] at h
  exact i.succ_ne_zero (h.symm.trans (Equiv.swap_apply_left t 0))

/-- Every integral `(d+1) × d` matrix admits a fixed affine offset and a fixed
first column making the augmented matrix unimodular for all integer parameters. -/
theorem primitivePencil {d : ℕ} (A : Matrix (Fin (d + 1)) (Fin d) ℤ) :
    ∃ (w : Fin (d + 1) → ℤ) (E : Matrix (Fin (d + 1)) (Fin d) ℤ),
      ∀ b : ℤ, IsUnit (augment w (b • A + E)).det := by
  classical
  induction d with
  | zero =>
    refine ⟨fun _ => 1, 0, fun b => ?_⟩
    simp
  | succ d ih =>
    -- Work in a basis adapted to the first column.
    obtain ⟨B, hB⟩ := exists_axis_basis (A.col 0)
    let std := Pi.basisFun ℤ (Fin (d + 1 + 1))
    let P := std.toMatrix B
    let C := B.toMatrix A.col
    have hPC : P * C = A := by
      ext i j
      simp [P, C, std, Module.Basis.toMatrix_apply]
    have hP : IsUnit P.det := std.isUnit_det B
    let D : Matrix (Fin (d + 1)) (Fin d) ℤ := C.submatrix Fin.succ Fin.succ
    obtain ⟨w, E, h⟩ := ih D
    let u : Fin (d + 1 + 1) → ℤ := Fin.cons 1 0
    let F : Matrix (Fin (d + 1 + 1)) (Fin (d + 1)) ℤ :=
      Matrix.of (Fin.cons (0 : Fin (d + 1) → ℤ) (augment w E))
    refine ⟨P.mulVec u, P * F, fun b => ?_⟩
    -- The deleted minor is exactly the smaller pencil, since `C` has zeros
    -- below its first entry in column zero.
    have hminor : (b • C + F).submatrix Fin.succ id = augment w (b • D + E) := by
      ext i j
      refine Fin.cases ?_ (fun k => ?_) j
      · change b • C i.succ 0 + augment w E i 0 = w i
        simp [C, Module.Basis.toMatrix_apply, hB]
      · rfl
    rw [← hPC, ← Matrix.mul_smul, ← Matrix.mul_add, ← mul_augment, Matrix.det_mul]
    apply hP.mul
    rw [det_augment_head, hminor]
    exact h b

end Erdos1Aux
