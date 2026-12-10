import Mathlib

/-! Integral decoding from the signed maximal minors of a perturbed trapezoidal matrix. -/

namespace DSS

open Matrix

variable {n : ℕ}

/-- Scale `H` and add a one immediately below each diagonal entry. -/
def pert (H : Matrix (Fin (n + 1)) (Fin n) ℤ) (t : ℤ) : Matrix (Fin (n + 1)) (Fin n) ℤ :=
  Matrix.of fun i j => t * H i j + if i = j.succ then 1 else 0

/-- Append `u` as the last column of `A`. -/
private def augment (A : Matrix (Fin (n + 1)) (Fin n) ℤ) (u : Fin (n + 1) → ℤ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun r c => Fin.lastCases (u r) (fun j : Fin n => A r j) c

@[simp] private lemma augment_last (A : Matrix (Fin (n + 1)) (Fin n) ℤ) (u : Fin (n + 1) → ℤ)
    (r : Fin (n + 1)) : augment A u r (Fin.last n) = u r := by
  simp [augment]

@[simp] private lemma augment_castSucc (A : Matrix (Fin (n + 1)) (Fin n) ℤ) (u : Fin (n + 1) → ℤ)
    (r : Fin (n + 1)) (j : Fin n) : augment A u r j.castSucc = A r j := by
  simp [augment]

/-- The bottom square block is upper triangular with ones on the diagonal. -/
private lemma det_pert_tail (H : Matrix (Fin (n + 1)) (Fin n) ℤ)
    (hH : ∀ i j, j.val < i.val → H i j = 0) (t : ℤ) :
    ((pert H t).submatrix Fin.succ id).det = 1 := by
  have upper : ((pert H t).submatrix Fin.succ id).IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    have h : j.val < i.succ.val := Nat.lt_succ_of_le hji.le
    simp [pert, hH _ _ h, hji.ne']
  have diag (i : Fin n) : H i.succ i = 0 := hH _ _ (Nat.lt_succ_self _)
  rw [det_of_isUpperTriangular upper]
  simp [pert, diag]

/-- Expanding along `e₀` selects exactly the bottom minor, with sign `(-1)^n`. -/
private lemma det_augment_e0 (A : Matrix (Fin (n + 1)) (Fin n) ℤ) :
    (augment A (Pi.single 0 1)).det = (-1 : ℤ) ^ n * (A.submatrix Fin.succ id).det := by
  have minor : (augment A (Pi.single 0 1)).submatrix Fin.succ Fin.castSucc =
      A.submatrix Fin.succ id := by
    ext i j
    simp
  rw [det_succ_column _ (Fin.last n), Fintype.sum_eq_single (0 : Fin (n + 1)) ?_]
  · simp [minor]
  · intro i hi
    simp [Pi.single_eq_of_ne hi]

/-- If the first `n` columns of a unimodular matrix are `A`, the last row of its
adjugate both gives the cofactor weights and detects the last basis coordinate. -/
private lemma decode_completion (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (A : Matrix (Fin (n + 1)) (Fin n) ℤ) (hC : IsUnit C.det)
    (hA : ∀ r (j : Fin n), C r j.castSucc = A r j) :
    ∃ w : Fin (n + 1) → ℤ,
      (∀ i, w i = (augment A (fun r => if r = i then 1 else 0)).det) ∧
      ∀ z : Fin (n + 1) → ℤ, (∑ i, w i * z i) = 0 → ∃ v : Fin n → ℤ, z = A *ᵥ v := by
  refine ⟨C.adjugate (Fin.last n), ?_, ?_⟩
  · intro i
    have hup : C.updateCol (Fin.last n) (Pi.single i 1) =
        augment A (fun r => if r = i then 1 else 0) := by
      ext r c
      cases c using Fin.lastCases with
      | last => simp [Pi.single_apply, eq_comm]
      | cast j => simp [Fin.castSucc_ne_last, hA]
    calc
      C.adjugate (Fin.last n) i = C.cramer (Pi.single i 1) (Fin.last n) := by
        rw [cramer_eq_adjugate_mulVec, mulVec_single_one, col_apply]
      _ = _ := by rw [cramer_apply, hup]
  · intro z hz
    change (C.adjugate *ᵥ z) (Fin.last n) = 0 at hz
    let x := C⁻¹ *ᵥ z
    have hx : x (Fin.last n) = 0 := by
      rw [show x = C⁻¹ *ᵥ z from rfl, C.nonsing_inv_apply hC, smul_mulVec, Pi.smul_apply,
        hz, smul_zero]
    refine ⟨fun j => x j.castSucc, ?_⟩
    calc
      z = C *ᵥ x := by rw [show x = C⁻¹ *ᵥ z from rfl, mulVec_mulVec, C.mul_nonsing_inv hC,
        one_mulVec]
      _ = _ := by
        funext r
        simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, hA, hx, mul_zero, add_zero]

/-- The signed minors of `V * pert H t` encode its integral column lattice: every
integer vector annihilated by the weights has integer coordinates in these columns. -/
theorem perturb_decoder {n : ℕ} (V U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hVU : V * U = 1) (hUV : U * V = 1) (H : Matrix (Fin (n + 1)) (Fin n) ℤ)
    (hH : ∀ i j, j.val < i.val → H i j = 0) (t : ℤ) :
    ∃ w : Fin (n + 1) → ℤ,
      (∀ i, w i = (Matrix.of (fun r c : Fin (n + 1) =>
        Fin.lastCases (if r = i then 1 else 0) (fun j : Fin n => (V * pert H t) r j) c)).det) ∧
      ∀ z : Fin (n + 1) → ℤ, (∑ i, w i * z i) = 0 →
        ∃ v : Fin n → ℤ, z = (V * pert H t) *ᵥ v := by
  let C := V * augment (pert H t) (Pi.single 0 1)
  have hV : IsUnit V := ⟨⟨V, U, hVU, hUV⟩, rfl⟩
  have hC : IsUnit C.det := by
    dsimp only [C]
    rw [det_mul, det_augment_e0, det_pert_tail H hH t, mul_one]
    exact ((isUnit_iff_isUnit_det V).mp hV).mul (isUnit_neg_one.pow n)
  apply decode_completion C (V * pert H t) hC
  intro r j
  simp only [C, mul_apply, augment_castSucc]

end DSS
