import FormalConjecturesUtil

/-! # Integer normals of bordered matrix pencils -/

namespace Erdos1.PencilBounds

open Matrix Filter
open scoped Topology

variable {d : ℕ} {S : Type*}

def borderX (v : Fin (d + 1) → S) (A : Matrix (Fin (d + 1)) (Fin d) S) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) S :=
  fun i j => Fin.cases (v i) (A i) j

/-- The signed maximal minors, with the signs of expansion along column zero. -/
def normal (B : Matrix (Fin (d + 1)) (Fin d) ℤ) : Fin (d + 1) → ℤ :=
  fun i => (borderX (Pi.single i 1) B).det

private theorem det_borderX_expand [CommRing S] (v : Fin (d + 1) → S)
    (B : Matrix (Fin (d + 1)) (Fin d) S) :
    (borderX v B).det = ∑ i : Fin (d + 1), (-1) ^ (i : ℕ) * v i * (B.submatrix i.succAbove id).det := by
  rw [Matrix.det_succ_column_zero]
  rfl

theorem normal_eq_signed_minor (B : Matrix (Fin (d + 1)) (Fin d) ℤ) (i : Fin (d + 1)) :
    normal B i = (-1) ^ (i : ℕ) * (B.submatrix i.succAbove id).det := by
  rw [normal, det_borderX_expand, Fintype.sum_eq_single i]
  · simp
  · intro j hji
    simp [Pi.single_eq_of_ne hji]

theorem normal_dotProduct_eq_det (B : Matrix (Fin (d + 1)) (Fin d) ℤ) (x : Fin (d + 1) → ℤ) :
    normal B ⬝ᵥ x = (borderX x B).det := by
  rw [det_borderX_expand, dotProduct]
  simp_rw [normal_eq_signed_minor]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm ..

private theorem updateCol_borderX (v x : Fin (d + 1) → S)
    (B : Matrix (Fin (d + 1)) (Fin d) S) :
    (borderX v B).updateCol 0 x = borderX x B := by
  ext i j
  refine Fin.cases ?_ (fun t => ?_) j <;> simp [borderX]

private theorem det_borderX_mulVec (v : Fin (d + 1) → ℤ)
    (B : Matrix (Fin (d + 1)) (Fin d) ℤ) (y : Fin (d + 1) → ℤ) :
    (borderX (borderX v B *ᵥ y) B).det = y 0 * (borderX v B).det := by
  let M := borderX v B
  have h : M *ᵥ y = fun r => ∑ j, y j • M r j := by
    funext r
    simp only [Matrix.mulVec_apply_eq_sum, smul_eq_mul, mul_comm]
  rw [← updateCol_borderX v]
  change (M.updateCol 0 (M *ᵥ y)).det = y 0 * M.det
  rw [h, Matrix.det_updateCol_sum, smul_eq_mul]

theorem exists_mulVec_of_normal_dotProduct_zero {v x : Fin (d + 1) → ℤ}
    {B : Matrix (Fin (d + 1)) (Fin d) ℤ} (hu : IsUnit (borderX v B).det)
    (hx : normal B ⬝ᵥ x = 0) : ∃ z : Fin d → ℤ, B *ᵥ z = x := by
  let M := borderX v B
  let y := M⁻¹ *ᵥ x
  have hy : M *ᵥ y = x := by
    rw [Matrix.mulVec_mulVec, M.mul_nonsing_inv hu, Matrix.one_mulVec]
  have hzero : y 0 = 0 := by
    have h := det_borderX_mulVec v B y
    change (borderX (M *ᵥ y) B).det = y 0 * M.det at h
    rw [hy, ← normal_dotProduct_eq_det, hx] at h
    exact (mul_eq_zero.mp h.symm).resolve_right hu.ne_zero
  refine ⟨fun j => y j.succ, ?_⟩
  funext i
  simpa [M, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_succ, borderX, hzero] using congrFun hy i

end Erdos1.PencilBounds
