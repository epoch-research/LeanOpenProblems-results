import Submission.Compose
import Submission.Stage
/-!
# Iteration of the cyclic block construction

One substitution strictly contracts the determinant relative to the sum direction.
Every substitution produces another admissible stage, so the ratios tend to zero.
-/
namespace CyclicPack.Stage
open Matrix Filter
open scoped Topology
variable {I : Type} [Fintype I] [DecidableEq I]

def stepStage (s : Stage I) (k : ℕ) : Stage (I × Fin (2*k+1)) where
  a := (s.a, Fin.last _)
  A := composeMat s.A k
  h := (3/2)*s.h
  hpos := mul_pos (by norm_num) s.hpos
  det_ne := by rw [composeMat_det]; exact mul_ne_zero (by positivity) s.det_ne
  columnSum := composeMat_cols s.A k s.a s.h s.columnSum
  short := s.shortLift k _ (composeMat_act s.A k)

theorem stepStage_density (s : Stage I) (k : ℕ) :
    (stepStage s k).density = (1+(1/2:ℚ)^(2*k+1))^(Fintype.card I)/(3/2)*s.density := by
  change |(composeMat s.A k).det| / (3/2 * s.h) = _ * (|s.A.det| / s.h)
  rw [composeMat_det, abs_mul, abs_of_pos (by positivity : 0 < (1+(1/2:ℚ)^(2*k+1)) ^ Fintype.card I)]
  ring

theorem exists_stage_pow (t : ℕ) : ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
    (s : Stage J), s.density ≤ (3/4:ℚ)^t := by
  induction t with
  | zero => exact ⟨Fin 1, inferInstance, inferInstance, base, by simp⟩
  | succ t ih =>
    obtain ⟨J, instJ, decJ, s, hs⟩ := ih
    obtain ⟨k, -, hk⟩ := exists_cycle_shrink (Fintype.card J)
    refine ⟨J × Fin (2*k+1), inferInstance, inferInstance, stepStage s k, ?_⟩
    rw [stepStage_density, pow_succ' _ t]
    exact mul_le_mul hk hs s.density_pos.le (by norm_num)

theorem exists_small_stage (C : ℝ) (hC : 0 < C) : ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
    (s : Stage J), (s.density : ℝ) < C := by
  have hlim : Tendsto (fun t : ℕ => (3/4 : ℝ)^t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨t, ht⟩ := (hlim.eventually_lt_const hC).exists
  obtain ⟨J, instJ, decJ, s, hs⟩ := exists_stage_pow t
  refine ⟨J, instJ, decJ, s, lt_of_le_of_lt ?_ ht⟩
  have hco := Rat.cast_le (K:=ℝ) (p:=s.density) (q:=(3/4:ℚ)^t) |>.mpr hs
  push_cast at hco
  exact hco
end CyclicPack.Stage
