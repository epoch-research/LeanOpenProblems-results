import FormalConjecturesUtil

/-! # Unimodular borders for integer matrix pencils -/

namespace Erdos1.Pencil

open Matrix

/-- Adjoin `v` as the first column of `A`. -/
def border {d : ℕ} {S : Type*} (v : Fin (d+1) → S) (A : Matrix (Fin (d+1)) (Fin d) S) :
    Matrix (Fin (d+1)) (Fin (d+1)) S := fun i j => Fin.cases (v i) (A i) j

variable {d : ℕ}

/-- Full-rank square part of integer Smith diagonalization. Only the two bases
are needed here, not positivity or divisibility of the diagonal entries.
Adapted from Chris Birkbeck's `Matrix/SmithNormalForm.lean` (Apache-2.0). -/
private theorem square_diagonalization (A : Matrix (Fin d) (Fin d) ℤ) (hd : A.det ≠ 0) :
    ∃ (a : Fin d → ℤ) (P Q : Matrix (Fin d) (Fin d) ℤ),
      IsUnit P.det ∧ IsUnit Q.det ∧ P * A * Q = diagonal a := by
  classical
  have hinj : Function.Injective A.mulVecLin := fun x y h ↦
    mulVec_injective_of_det_ne_zero hd (by simpa using h)
  let e := Pi.basisFun ℤ (Fin d)
  obtain ⟨b, a, c, hc⟩ := Submodule.exists_smith_normal_form_of_rank_eq e
    (LinearMap.finrank_range_of_inj hinj)
  let r := c.map (LinearEquiv.ofInjective A.mulVecLin hinj).symm
  have hvec (j : Fin d) : A *ᵥ r j = a j • b j := by
    change A.mulVecLin (r j) = _
    rw [← hc j]
    simp [r, Module.Basis.map_apply]
  let B := e.toMatrix b
  let Q := e.toMatrix r
  have hB : IsUnit B.det := by simpa only [Module.Basis.det_apply] using e.isUnit_det b
  have hQ : IsUnit Q.det := by simpa only [Module.Basis.det_apply] using e.isUnit_det r
  have hAQ : A * Q = B * diagonal a := by
    ext i j
    rw [Matrix.mul_diagonal]
    change (A *ᵥ r j) i = b j i * a j
    simp [hvec, mul_comm]
  refine ⟨a, B⁻¹, Q, B.isUnit_nonsing_inv_det hB, hQ, ?_⟩
  rw [Matrix.mul_assoc, hAQ, B.nonsing_inv_mul_cancel_left _ hB]

/-- Transform the first `d` rows by `P` and take the sum of *all* rows as the last row. -/
private def rowChange (P : Matrix (Fin d) (Fin d) ℤ) : Matrix (Fin (d+1)) (Fin (d+1)) ℤ :=
  fun i => Fin.lastCases (fun _ => 1) (fun i => Fin.lastCases 0 (P i)) i

private theorem det_rowChange (P : Matrix (Fin d) (Fin d) ℤ) : (rowChange P).det = P.det := by
  have hsub : (rowChange P).submatrix Fin.castSucc Fin.castSucc = P := by
    ext i j
    simp [rowChange]
  rw [Matrix.det_succ_column _ (Fin.last d), Fin.sum_univ_castSucc]
  simp only [Fin.succAbove_last, hsub]
  simp [rowChange, ← two_mul, pow_mul]

/-- In these row and column coordinates the rectangular matrix is diagonal on top, zero below. -/
private theorem reduced (T : Matrix (Fin (d+1)) (Fin d) ℤ) (hs : ∀ j, ∑ i, T i j = 0)
    (P Q : Matrix (Fin d) (Fin d) ℤ) (a : Fin d → ℤ)
    (h : P * T.submatrix Fin.castSucc id * Q = diagonal a) (i : Fin (d+1)) (j : Fin d) :
    (rowChange P * T * Q) i j = if i = j.castSucc then a j else 0 := by
  have top (r s : Fin d) : (rowChange P * T) r.castSucc s =
      (P * T.submatrix Fin.castSucc id) r s := by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.mul_apply]
    simp [rowChange]
  have bot (s : Fin d) : (rowChange P * T) (Fin.last d) s = 0 := by
    simpa [Matrix.mul_apply, rowChange] using hs s
  refine Fin.lastCases ?_ (fun r => ?_) i
  · simp [Matrix.mul_apply, bot, (Fin.castSucc_ne_last j).symm]
  · rw [Matrix.mul_apply]
    simp_rw [top]
    rw [← Matrix.mul_apply, h]
    by_cases hr : r = j <;> simp [hr]

/-- When `D` is supported above the diagonal of its *bordered* matrix, take the
constant columns from the identity. Every resulting matrix is upper unitriangular. -/
private theorem triangular_pencil (D : Matrix (Fin (d+1)) (Fin d) ℤ)
    (hz : ∀ i j, j.succ ≤ i → D i j = 0) :
    ∃ (v : Fin (d+1) → ℤ) (E : Matrix (Fin (d+1)) (Fin d) ℤ),
      ∀ k : ℤ, (border v (k • D + E)).det = 1 := by
  let I : Matrix (Fin (d+1)) (Fin (d+1)) ℤ := 1
  let v := fun i => I i 0
  let E := I.submatrix id Fin.succ
  refine ⟨v, E, fun k => ?_⟩
  let M := border v (k • D + E)
  have heq (i j : Fin (d+1)) : j ≤ i → M i j = I i j := by
    refine Fin.cases ?_ (fun t => ?_) j
    · intro _; rfl
    · intro ht
      simp [M, border, E, hz i t ht]
  have htri : M.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    rw [heq i j hij.le]
    exact Matrix.one_apply_ne hij.ne'
  change M.det = 1
  rw [Matrix.det_of_isUpperTriangular htri]
  simp [heq, I]

/-- Right column change that fixes the first column and acts by `Q` on the rest. -/
private def colChange (Q : Matrix (Fin d) (Fin d) ℤ) : Matrix (Fin (d+1)) (Fin (d+1)) ℤ :=
  fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun t => Fin.cases 0 (Q t) j) i

private theorem border_mul (v : Fin (d+1) → ℤ) (A : Matrix (Fin (d+1)) (Fin d) ℤ)
    (Q : Matrix (Fin d) (Fin d) ℤ) : border v A * colChange Q = border v (A * Q) := by
  ext i j
  refine Fin.cases ?_ (fun t => ?_) j <;>
    rw [Matrix.mul_apply, Fin.sum_univ_succ] <;> simp [colChange, border, Matrix.mul_apply]

private theorem mul_border (L : Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
    (v : Fin (d+1) → ℤ) (A : Matrix (Fin (d+1)) (Fin d) ℤ) :
    L * border v A = border (L *ᵥ v) (L * A) := by
  ext i j
  refine Fin.cases ?_ (fun t => ?_) j <;> simp [border, Matrix.mul_apply, Matrix.mulVec_apply_eq_sum]

/-- A full-rank, column-sum-zero rectangular integer matrix admits an affine
perturbation and fixed first column giving unit determinant at every integer. -/
theorem exists_unit_border {d : ℕ} (T : Matrix (Fin (d+1)) (Fin d) ℤ)
    (hs : ∀ j, ∑ i, T i j = 0) (hd : (T.submatrix Fin.castSucc id).det ≠ 0) :
    ∃ (v : Fin (d+1) → ℤ) (E : Matrix (Fin (d+1)) (Fin d) ℤ),
      ∀ k : ℤ, IsUnit (border v (k • T + E)).det := by
  obtain ⟨a, P, Q, hP, hQ, h⟩ := square_diagonalization _ hd
  let L := rowChange P
  have hL : IsUnit L.det := by simpa only [L, det_rowChange] using hP
  have hz (i : Fin (d+1)) (j : Fin d) (hji : j.succ ≤ i) : (L * T * Q) i j = 0 := by
    have hne : i ≠ j.castSucc := (lt_of_lt_of_le j.castSucc_lt_succ hji).ne'
    exact (reduced T hs P Q a h i j).trans (if_neg hne)
  obtain ⟨v, E, hdet⟩ := triangular_pencil _ hz
  let w := L⁻¹ *ᵥ v
  let F := L⁻¹ * (E * Q⁻¹)
  have hw : L *ᵥ w = v := by
    simp only [w, Matrix.mulVec_mulVec, L.mul_nonsing_inv hL, Matrix.one_mulVec]
  have hF : L * F * Q = E := by
    simp only [F, L.mul_nonsing_inv_cancel_left _ hL, Q.nonsing_inv_mul_cancel_right _ hQ]
  refine ⟨w, F, fun k => ?_⟩
  have hu : IsUnit (L * border w (k • T + F) * colChange Q).det := by
    rw [mul_border, border_mul, hw, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul,
      Matrix.smul_mul, hF, hdet k]
    exact isUnit_one
  rw [Matrix.det_mul, Matrix.det_mul] at hu
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu)

end Erdos1.Pencil

-- Verified with `lake env lean Submission/Pencil.lean` (Lean 4.33.1).
