import Submission.PrimitiveWrap
import Submission.Stable
import Submission.CofactorGrowth
import Submission.LiftGlue

/-! # Small determinants give short-relation-free integer weights -/

namespace ErdosOne
open Filter Matrix

/-- A lattice with arbitrarily small relative determinant and no short vector in the slab
    yields integer weights with arbitrarily small relative height. -/
theorem slab_to_weights
    (hSlab : ∀ C > (0:ℝ), ∃ (d : ℕ) (M : Matrix (Fin d) (Fin d) ℤ),
      0 < M.det ∧ (M.det:ℝ) < C * (2:ℝ)^d ∧
      ∀ z : Fin d → ℤ, (∀ i, |(M.mulVec z) i| < 2) → |∑ i, (M.mulVec z) i| < 2 → z = 0) :
    ∀ C > (0:ℝ), ∃ (d k : ℕ) (a : Fin (d+1) → ℤ), 0 < k ∧
      (∀ i, ((a i).natAbs : ℝ) ≤ C * (2:ℝ)^(d*k)) ∧
      ∀ z : Fin (d+1) → ℤ, (∀ i, (z i).natAbs < 2^k) → (∑ i, z i * a i) = 0 → ∀ i, z i = 0 := by
  apply slab_to_weights_aux (fun P => exists_pert_cof P) ?_ ?_ hSlab
  · intro d M E hpos hgap
    obtain ⟨T, hT⟩ := stable_snoc M hpos.ne' hgap E
    refine ⟨T, Eventually.of_forall (fun k => ?_)⟩
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using hT k
  · intro d M E T C hpos hM
    let P : Matrix (Fin (d+1)) (Fin d) ℤ := Fin.snoc M (fun j => -∑ i, M i j)
    have hc (i : Fin d) : P i.castSucc = M i := @Fin.snoc_castSucc d (fun _ ↦ Fin d → ℤ) _ M i
    have hl : P (Fin.last d) = fun j => -∑ i, M i j := @Fin.snoc_last d (fun _ ↦ Fin d → ℤ) _ M
    have hsum : ∑ i, P i = 0 := by
      funext j
      change (∑ i, P i) j = 0
      rw [Finset.sum_apply, Fin.sum_univ_castSucc (fun i => P i j)]
      rw [Finset.sum_congr rfl (fun i _ => congrFun (hc i) j), congrFun hl j]
      exact add_neg_cancel _
    apply eventually_minors_offset_le P E hsum (Fin.last d) T
    have hsub : P.submatrix (Fin.last d).succAbove id = M := by
      ext i j
      simpa only [Matrix.submatrix_apply, Fin.succAbove_last, id_eq] using congrFun (hc i) j
    rw [hsub, abs_of_pos (by exact_mod_cast hpos : 0 < (M.det : ℝ)), one_div, inv_pow, ← div_eq_inv_mul]
    exact (div_lt_iff₀ (by positivity)).mpr hM

end ErdosOne
