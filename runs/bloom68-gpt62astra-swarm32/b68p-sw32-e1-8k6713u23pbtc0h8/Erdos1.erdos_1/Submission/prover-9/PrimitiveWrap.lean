import Submission.EApprox
import Submission.Triang
import Submission.Saturation

/-! # Saturation of the perturbed column lattice -/

namespace ErdosOne

theorem exists_pert_cof {d : ℕ} (P : Matrix (Fin (d+1)) (Fin d) ℤ) :
    ∃ E : Matrix (Fin (d+1)) (Fin d) ℤ, ∀ (s : ℤ) (z : Fin (d+1) → ℤ),
      (∑ i, ((-1 : ℤ)^i.val * ((s • P + E).submatrix i.succAbove id).det) * z i) = 0 →
      ∃ y : Fin d → ℤ, (s • P + E).mulVec y = z := by
  obtain ⟨U, hU, htr⟩ := exists_upper_row_echelon (by omega : d ≤ d+1) P
  obtain ⟨E, hE⟩ := exists_unimod_bottom_pert P U hU htr
  exact ⟨E, fun s z hz => saturate_cof _ U hU (hE s) z hz⟩
end ErdosOne
