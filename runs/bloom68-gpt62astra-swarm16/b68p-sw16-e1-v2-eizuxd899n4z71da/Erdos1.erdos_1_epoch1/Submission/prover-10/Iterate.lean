import Submission.Stage
import Submission.Compose

/-! Iteration of the odd cyclic substitution. -/
namespace CyclicPack
open Matrix Filter
open scoped Topology

namespace Stage

def expanded {I : Type} [DecidableEq I] [Fintype I] (s : Stage I) (k : ℕ) : Stage (I × Fin (2*k+1)) where
  a := (s.a, Fin.last (2*k))
  A := composeMat s.A k
  h := (3/2) * s.h
  hpos := mul_pos (by norm_num) s.hpos
  det_ne := by rw [composeMat_det]; exact mul_ne_zero (by positivity) s.det_ne
  columnSum := composeMat_cols s.A k s.a s.h s.columnSum
  short := s.shortLift k (composeMat s.A k) (fun v i j => composeMat_act s.A k v i j)

theorem density_expanded {I : Type} [DecidableEq I] [Fintype I] (s : Stage I) (k : ℕ) :
    (s.expanded k).density = ((1+(1/2:ℚ)^(2*k+1))^(Fintype.card I)/(3/2)) * s.density := by
  unfold density
  change |(composeMat s.A k).det| / ((3/2) * s.h) = _
  rw [composeMat_det, abs_mul, abs_of_pos (by positivity : 0 < (1+(1/2:ℚ)^(2*k+1))^(Fintype.card I))]
  ring

theorem exists_small {C : ℝ} (hC : 0 < C) : ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
    (s : Stage I), ((s.density : ℚ) : ℝ) < C := by
  have hstep (m : ℕ) : ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (s : Stage I),
        s.density ≤ (3/4 : ℚ)^m := by
    induction m with
    | zero => exact ⟨Fin 1, inferInstance, inferInstance, base, by simp⟩
    | succ m ih =>
      obtain ⟨I, fi, de, s, hs⟩ := ih
      letI := fi; letI := de
      obtain ⟨k, _, hk⟩ := exists_cycle_shrink (Fintype.card I)
      refine ⟨I × Fin (2*k+1), inferInstance, inferInstance, s.expanded k, ?_⟩
      rw [density_expanded, pow_succ' (3/4 : ℚ)]
      exact mul_le_mul hk hs s.density_pos.le (by norm_num)
  obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num : (3:ℝ)/4 < 1)).eventually_lt_const hC).exists
  obtain ⟨I, fi, de, s, hs⟩ := hstep m
  have hsr : (s.density : ℝ) ≤ (((3/4 : ℚ)^m : ℚ) : ℝ) := by exact_mod_cast hs
  push_cast at hsr
  exact ⟨I, fi, de, s, hsr.trans_lt hm⟩
end Stage
end CyclicPack
