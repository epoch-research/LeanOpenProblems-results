import Submission.IntegerBridge

/-!
# Elementary primitive approximation ingredients

Integer Smith factorization and a determinant-one completion for the flat
bidiagonal perturbation.  This file contains no approximation axiom.
-/

noncomputable section

open scoped BigOperators
open Matrix Module

namespace Erdos1IntegerBridge

/-- The existing PID theorem supplies exactly the two unimodular factors
needed to reduce the flat approximation problem to a diagonal matrix. -/
theorem integer_smith_factorization {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : A.det ≠ 0) :
    ∃ (U V : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ),
      IsUnit U.det ∧ IsUnit V.det ∧ A = U * diagonal d * V := by
  let f := Matrix.toLin' A
  have hf : Function.Injective f := A.mulVec_injective_of_det_ne_zero hA
  let b := Pi.basisFun ℤ (Fin n)
  obtain ⟨bM, d, bN, hd⟩ :=
    f.range.exists_smith_normal_form_of_rank_eq b (LinearMap.finrank_range_of_inj hf)
  let e := LinearEquiv.ofInjective f hf
  let bN' := bN.map e.symm
  have hmap : ∀ i, f (bN' i) = d i • bM i := by
    intro i
    change f (e.symm (bN i)) = _
    rw [LinearEquiv.ofInjective_symm_apply]
    exact hd i
  have hdiag : LinearMap.toMatrix bN' bM f = diagonal d := by
    ext i j
    simp only [LinearMap.toMatrix_apply, hmap, map_smul, Basis.repr_self,
      Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst i; simp
    · simp [hij, Ne.symm hij]
  refine ⟨b.toMatrix bM, bN'.toMatrix b, d, ?_, ?_, ?_⟩
  · exact Matrix.isUnit_det_of_right_inverse (b.toMatrix_mul_toMatrix_flip bM)
  · exact Matrix.isUnit_det_of_right_inverse (bN'.toMatrix_mul_toMatrix_flip b)
  · have h := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b bN' b bM f
    rw [hdiag] at h
    simpa [b, f, LinearMap.toMatrix_eq_toMatrix'] using h.symm

/-- The rectangular lower-bidiagonal part, including the final completion row. -/
def bidiagonalColumns {n : ℕ} (d : Fin n → ℤ) (t : ℤ) :
    Matrix (Fin (n + 1)) (Fin n) ℤ := fun i j =>
  if i.val = j.val then t * d j else if i.val = j.val + 1 then 1 else 0

/-- Column zero makes the row sums exactly the first unit vector. -/
def flatCompletion {n : ℕ} (d : Fin n → ℤ) (t : ℤ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := fun i =>
  Fin.cases ((if i = 0 then 1 else 0) - ∑ j, bidiagonalColumns d t i j)
    (bidiagonalColumns d t i)

lemma flatCompletion_row_sum {n : ℕ} (d : Fin n → ℤ) (t : ℤ) (i : Fin (n + 1)) :
    ∑ j, flatCompletion d t i j = if i = 0 then 1 else 0 := by
  rw [Fin.sum_univ_succ]
  simp [flatCompletion]

/-- The completion is unimodular for every integer parameter, not just along
an arithmetic progression. -/
theorem flatCompletion_det {n : ℕ} (d : Fin n → ℤ) (t : ℤ) :
    (flatCompletion d t).det = 1 := by
  let A := flatCompletion d t
  let B := A.updateCol 0 (fun i => ∑ j, A i j)
  have hdet : B.det = A.det := by
    simpa [B] using Matrix.det_updateCol_sum A 0 (fun _ => (1 : ℤ))
  have hcol : ∀ i, B i 0 = if i = 0 then 1 else 0 := by
    intro i
    simp [B, A, flatCompletion_row_sum]
  have htri : (B.submatrix Fin.succ Fin.succ).IsUpperTriangular := by
    intro i j hij
    have hij' : j.val < i.val := hij
    simp [B, A, Matrix.submatrix_apply,
      flatCompletion, bidiagonalColumns, show ¬i.val + 1 = j.val by omega,
      show ¬i.val = j.val by omega]
  have hminor : (B.submatrix Fin.succ Fin.succ).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    apply Finset.prod_eq_one
    intro i _
    simp [B, A, Matrix.submatrix_apply,
      flatCompletion, bidiagonalColumns]
  rw [← hdet, Matrix.det_succ_column_zero]
  simp_rw [hcol, mul_ite, ite_mul, mul_zero, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.val_zero,
    pow_zero, one_mul, Fin.succAbove_zero, hminor]

/-- The last column of an integral unimodular inverse is an integral normal. -/
def completionNormal {n : ℕ} (E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    Fin (n + 1) → ℤ := fun j => E⁻¹ j (Fin.last n)

/-- A unimodular completion proves saturation directly: the full integer
kernel, rather than only a finite-index sublattice, is the displayed row image. -/
theorem kernel_eq_rows_of_isUnit_det {n : ℕ}
    (E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (hE : IsUnit E.det)
    (x : Fin (n + 1) → ℤ) :
    (∑ j, x j * completionNormal E j) = 0 ↔
      ∃ z : Fin n → ℤ, ∀ j, x j = ∑ i, z i * E i.castSucc j := by
  constructor
  · intro hx
    let y := Matrix.vecMul x E⁻¹
    have hylast : y (Fin.last n) = 0 := hx
    have hy : Matrix.vecMul y E = x := by
      dsimp only [y]
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul E hE, Matrix.vecMul_one]
    refine ⟨fun i => y i.castSucc, fun j => ?_⟩
    have hj := congrFun hy j
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc, hylast, zero_mul,
      add_zero] at hj
    exact hj.symm
  · rintro ⟨z, hz⟩
    simp_rw [hz, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    have hr := congrFun (congrFun (Matrix.mul_nonsing_inv E hE) i.castSucc) (Fin.last n)
    have hr' : ∑ j, E i.castSucc j * completionNormal E j = 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_ne_last, completionNormal] using hr
    simp only [mul_assoc, ← Finset.mul_sum, hr', mul_zero]

/-- The primitive normal in the diagonal perturbation has exactly the desired
integer kernel for every parameter. -/
theorem flatCompletion_kernel {n : ℕ} (d : Fin n → ℤ) (t : ℤ)
    (x : Fin (n + 1) → ℤ) :
    (∑ j, x j * completionNormal (flatCompletion d t) j) = 0 ↔
      ∃ z : Fin n → ℤ, ∀ j, x j = ∑ i, z i * flatCompletion d t i.castSucc j := by
  apply kernel_eq_rows_of_isUnit_det
  rw [flatCompletion_det]
  exact isUnit_one

/-- Lift a projected matrix into the flat hyperplane by adding coordinate zero. -/
def flatRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin m) (Fin (n + 1)) ℤ := fun i => Fin.cases (-∑ j, A i j) (A i)

@[simp] lemma flatRows_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) :
    flatRows A i 0 = -∑ j, A i j := rfl

@[simp] lemma flatRows_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (i : Fin m) (j : Fin n) : flatRows A i j.succ = A i j := rfl

lemma flatRows_row_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) :
    ∑ j, flatRows A i j = 0 := by rw [Fin.sum_univ_succ]; simp

/-- Extend an integer coordinate change while fixing the all-ones normal. -/
def flatExtension {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Fin.cases (Fin.cases 1 (fun _ => 0))
    (fun i => Fin.cases (1 - ∑ j, V i j) (V i))

@[simp] lemma flatExtension_row_sum {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ)
    (i : Fin (n + 1)) : ∑ j, flatExtension V i j = 1 := by
  refine Fin.cases ?_ (fun i => ?_) i <;> rw [Fin.sum_univ_succ] <;> simp [flatExtension]

lemma flatExtension_det {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) :
    (flatExtension V).det = V.det := by
  rw [Matrix.det_succ_row_zero]
  have hrow : ∀ i, flatExtension V 0 i = if i = 0 then 1 else 0 := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [flatExtension]
  simp_rw [hrow, mul_ite, ite_mul, mul_zero, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.val_zero,
    pow_zero, one_mul, mul_one, Fin.succAbove_zero]
  rfl

lemma flatRows_mul_flatExtension {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (V : Matrix (Fin n) (Fin n) ℤ) :
    flatRows A * flatExtension V = flatRows (A * V) := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [Matrix.mul_apply, Fin.sum_univ_succ, flatRows_zero, flatRows_succ,
      flatExtension, Fin.cases_zero, Fin.cases_succ, mul_one]
    simp only [mul_sub, mul_one, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_succ, flatRows_zero, flatRows_succ,
      flatExtension, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]

lemma flatRows_mul {l m n : ℕ} (U : Matrix (Fin l) (Fin m) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) : flatRows (U * A) = U * flatRows A := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [flatRows_zero, Matrix.mul_apply, mul_neg, Finset.sum_neg_distrib,
      Finset.mul_sum]
    rw [Finset.sum_comm]
  · simp only [flatRows_succ, Matrix.mul_apply]

lemma bidiagonalColumns_affine {n : ℕ} (d : Fin n → ℤ) (t : ℤ)
    (i j : Fin n) : bidiagonalColumns d t i.castSucc j =
      t * diagonal d i j + bidiagonalColumns d 0 i.castSucc j := by
  by_cases hij : i = j
  · subst i
    simp [bidiagonalColumns]
  · have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [bidiagonalColumns, hij, hij']

lemma flatCompletion_topRows_affine {n : ℕ} (d : Fin n → ℤ) (t : ℤ) :
    (flatCompletion d t).submatrix Fin.castSucc id =
      t • flatRows (diagonal d) + (flatCompletion d 0).submatrix Fin.castSucc id := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j
  · have hs : (∑ j, bidiagonalColumns d t i.castSucc j) =
        t * (∑ j, diagonal d i j) + ∑ j, bidiagonalColumns d 0 i.castSucc j := by
      calc
        _ = ∑ j, (t * diagonal d i j + bidiagonalColumns d 0 i.castSucc j) :=
          Finset.sum_congr rfl (fun j _ => bidiagonalColumns_affine d t i j)
        _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
    simp only [Matrix.submatrix_apply, id_eq, flatCompletion, Fin.cases_zero,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, flatRows_zero, hs]
    ring
  · simpa [flatCompletion] using bidiagonalColumns_affine d t i j

lemma flatCompletion_last_row {n : ℕ} (d : Fin n → ℤ) (t : ℤ) :
    flatCompletion d t (Fin.last n) = flatCompletion d 0 (Fin.last n) := by
  have hproj : ∀ j : Fin n, bidiagonalColumns d t (Fin.last n) j =
      bidiagonalColumns d 0 (Fin.last n) j := by
    intro j
    simp [bidiagonalColumns, show n ≠ j.val by omega]
  ext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp only [flatCompletion, Fin.cases_zero,
    Fin.cases_succ, hproj]

/-- Every nonsingular integral projected lattice admits a bounded affine
perturbation with a unimodular completion, after an integer row basis change.
The coordinate change coming from Smith form fixes the flat normal. -/
theorem exists_primitive_perturbation {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : A.det ≠ 0) :
    ∃ (U : Matrix (Fin n) (Fin n) ℤ)
      (R P : Matrix (Fin n) (Fin (n + 1)) ℤ)
      (E : ℤ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ),
      IsUnit U.det ∧ R = U * flatRows A ∧
      ∀ t, IsUnit (E t).det ∧
        (E t).submatrix Fin.castSucc id = t • R + P ∧
        E t (Fin.last n) = E 0 (Fin.last n) := by
  obtain ⟨W, V, d, hW, hV, hfac⟩ := integer_smith_factorization A hA
  let E := fun t => flatCompletion d t * flatExtension V
  let R := flatRows (diagonal d * V)
  let P := (flatCompletion d 0).submatrix Fin.castSucc id * flatExtension V
  refine ⟨W⁻¹, R, P, E, Matrix.isUnit_nonsing_inv_det W hW, ?_, ?_⟩
  · rw [← flatRows_mul]
    dsimp [R]
    congr 1
    simp only [hfac, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul W hW, Matrix.one_mul]
  · intro t
    refine ⟨?_, ?_, ?_⟩
    · dsimp [E]
      rw [Matrix.det_mul, flatCompletion_det, one_mul, flatExtension_det]
      exact hV
    · have he : (E t).submatrix Fin.castSucc id =
          (flatCompletion d t).submatrix Fin.castSucc id * flatExtension V := rfl
      rw [he, flatCompletion_topRows_affine, Matrix.add_mul, Matrix.smul_mul,
        flatRows_mul_flatExtension]
    · ext j
      simp only [E, Matrix.mul_apply, flatCompletion_last_row d t]

lemma rows_of_adjugate_dot_eq_zero {n : ℕ}
    (E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (hE : IsUnit E.det)
    (x : Fin (n + 1) → ℤ)
    (hx : (∑ j, x j * E.adjugate j (Fin.last n)) = 0) :
    ∃ z : Fin n → ℤ, ∀ j, x j = ∑ i, z i * E i.castSucc j := by
  apply (kernel_eq_rows_of_isUnit_det E hE x).mp
  simp only [completionNormal, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
  calc
    (∑ j, x j * (Ring.inverse E.det * E.adjugate j (Fin.last n))) =
        Ring.inverse E.det * ∑ j, x j * E.adjugate j (Fin.last n) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := by rw [hx, mul_zero]

end Erdos1IntegerBridge
