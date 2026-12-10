import Submission.Compose
import Submission.Stage

/-! Iterating the odd-cycle replacement shrinks the chart's maximal minors. -/
namespace CyclicPack.Stage
open Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Replace every coordinate by `2*k+1` coordinates. -/
def liftStage (s : Stage I) (k : ℕ) : Stage (I × Fin (2*k+1)) where
  a := (s.a, Fin.last _)
  A := composeMat s.A k
  h := (3/2) * s.h
  hpos := mul_pos (by norm_num) s.hpos
  det_ne := by rw [composeMat_det]; exact mul_ne_zero (by positivity) s.det_ne
  columnSum := composeMat_cols s.A k s.a s.h s.columnSum
  short := s.shortLift k _ (fun v i j => composeMat_act s.A k v i j)

lemma density_liftStage (s : Stage I) (k : ℕ) : (liftStage s k).density =
    ((1+(1/2:ℚ)^(2*k+1))^Fintype.card I/(3/2))*s.density := by
  simp only [density, liftStage, composeMat_det, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (1+(1/2:ℚ)^(2*k+1))^Fintype.card I)]
  ring

theorem small_stage (n : ℕ) : ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (s : Stage I),
    s.density ≤ (3/4:ℚ)^n := by
  induction n with
  | zero => exact ⟨Fin 1, inferInstance, inferInstance, base, by simp⟩
  | succ n ih =>
    obtain ⟨I, instF, instD, s, hs⟩ := ih
    obtain ⟨k, _, hk⟩ := exists_cycle_shrink (Fintype.card I)
    refine ⟨I × Fin (2*k+1), inferInstance, inferInstance, liftStage s k, ?_⟩
    rw [density_liftStage, pow_succ' (3/4:ℚ) n]
    exact mul_le_mul hk hs s.density_pos.le (by norm_num)

end CyclicPack.Stage
