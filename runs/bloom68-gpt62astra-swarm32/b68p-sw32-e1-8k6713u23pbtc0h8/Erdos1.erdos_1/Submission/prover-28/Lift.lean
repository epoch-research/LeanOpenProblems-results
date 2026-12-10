import Submission.PrimitiveWrap
import Submission.Stable
import Submission.CofactorGrowth
import Submission.LiftGlue

/-! # Small determinants give short-relation-free integer weights -/

namespace ErdosOne
open Filter Matrix

/-- Turn slab-admissible lattices of arbitrarily small relative determinant into integer
weight vectors of arbitrarily small relative height with no short signed relation. -/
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
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using eventually_snoc_det_le M E T hpos.le hM

end ErdosOne
