import Submission.Core

/-! # Initial gate and invariance under relabeling -/

namespace Erdos1Construction
open Matrix
open scoped BigOperators
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem baseGate : Gate (1 : Matrix (Fin 1) (Fin 1) ℚ) (0 : Fin 1) := by
  constructor
  · intro z hz
    funext i
    have hi : |(z i : ℚ)| < 1 := by simpa using hz i
    have hi' : |z i| < (1 : ℤ) := by exact_mod_cast hi
    have := abs_lt.mp hi'
    change z i = 0
    omega
  · intro z c hz
    have h0 : |(z 0 : ℚ) + c| < 1 := by simpa using hz 0
    simp only [Fin.sum_univ_one]
    constructor <;> intro _ <;> linarith [(abs_lt.mp h0).1, (abs_lt.mp h0).2]

theorem safe_reindex {B : Matrix ι ι ℚ} (e : ι ≃ κ) (hB : Safe B) :
    Safe (Matrix.reindex e e B) := by
  intro z hz
  have h0 := hB (fun i => z (e i)) (fun i => by
    have h := hz (e i)
    simp only [Matrix.reindex_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      Equiv.symm_apply_apply] at h ⊢
    rw [← e.sum_comp] at h
    simpa only [Equiv.symm_apply_apply] using h)
  funext j
  simpa using congrFun h0 (e.symm j)

theorem colSum_reindex {B : Matrix ι ι ℚ} {s : ℚ} (e : ι ≃ κ) (hc : ColSum B s) :
    ColSum (Matrix.reindex e e B) s := by
  intro j
  simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using (e.symm.sum_comp (fun i => B i (e.symm j))).trans (hc _)

end Erdos1Construction
