import Submission.Stage
import Submission.Compose

/-! Iterating the odd-cycle replacement lowers the normalized determinant geometrically. -/
namespace CyclicPack
open Matrix
namespace Stage

variable {I : Type} [Fintype I] [DecidableEq I]

private def augment (s : Stage I) (k : ℕ) : Stage (I × Fin (2*k+1)) where
  a := (s.a, Fin.last _)
  A := composeMat s.A k
  h := 3 / 2 * s.h
  hpos := mul_pos (by norm_num) s.hpos
  det_ne := by rw [composeMat_det]; exact mul_ne_zero (by positivity) s.det_ne
  columnSum := composeMat_cols s.A k s.a s.h s.columnSum
  short := s.shortLift k _ (composeMat_act s.A k)

private theorem density_augment (s : Stage I) (k : ℕ) :
    (augment s k).density = s.density * ((1+(1/2:ℚ)^(2*k+1))^Fintype.card I/(3/2)) := by
  change |(composeMat s.A k).det|/(3/2*s.h) = _
  rw [composeMat_det, abs_mul, abs_of_nonneg (show 0 ≤ (1+(1/2:ℚ)^(2*k+1))^Fintype.card I by positivity)]
  simp only [density]; ring

theorem stages (m : ℕ) : ∃ (J : Type) (f : Fintype J) (e : DecidableEq J) (s : @Stage J f e),
    @density J f e s ≤ (3/4)^m := by
  induction m with
  | zero => exact ⟨Fin 1, inferInstance, inferInstance, base, by simp⟩
  | succ m ih =>
    obtain ⟨J, f, e, s, h⟩ := ih
    letI := f
    letI := e
    obtain ⟨k, -, hk⟩ := exists_cycle_shrink (Fintype.card J)
    refine ⟨J × Fin (2*k+1), inferInstance, inferInstance, augment s k, ?_⟩
    rw [density_augment, pow_succ (3/4 : ℚ) m]
    exact mul_le_mul h hk (by positivity) (by norm_num)

end Stage
end CyclicPack
