import Submission.Stage
import Submission.Compose

/-! Iteration of block substitutions produces arbitrarily small ratios. -/
namespace CyclicPack.Stage
open Matrix Filter
open scoped Topology
variable {I : Type} [Fintype I] [DecidableEq I]

def lift (s : Stage I) (k : ℕ) : Stage (I × Fin (2*k+1)) where
  a := (s.a, Fin.last _)
  A := composeMat s.A k
  h := (3/2)*s.h
  hpos := mul_pos (by norm_num) s.hpos
  det_ne := by rw [composeMat_det]; exact mul_ne_zero (by positivity) s.det_ne
  columnSum := composeMat_cols _ _ _ _ s.columnSum
  short := s.shortLift k (composeMat s.A k) (composeMat_act s.A k)

theorem density_lift (s : Stage I) (k : ℕ) :
    (s.lift k).density = ((1+(1/2 : ℚ)^(2*k+1))^(Fintype.card I)/(3/2))*s.density := by
  change |(composeMat s.A k).det| / ((3/2)*s.h) = _ * (|s.A.det|/s.h)
  rw [composeMat_det, abs_mul, abs_of_pos (by positivity : 0 < (1+(1/2 : ℚ)^(2*k+1))^Fintype.card I)]
  ring

theorem density_lift_pow (n : ℕ) : ∃ (I : Type) (f : Fintype I) (d : DecidableEq I)
    (s : @Stage I f d), s.density ≤ (3/4 : ℚ)^n := by
  induction n with
  | zero => exact ⟨Fin 1, inferInstance, inferInstance, base, by simp⟩
  | succ n ih =>
    obtain ⟨J, fi, di, s, h⟩ := ih
    letI := fi; letI := di
    obtain ⟨k, _, hk⟩ := exists_cycle_shrink (Fintype.card J)
    refine ⟨_, inferInstance, inferInstance, s.lift k, ?_⟩
    rw [density_lift, pow_succ' (3/4:ℚ) n]
    exact mul_le_mul hk h s.density_pos.le (by norm_num)

theorem exists_stage_small (C : ℝ) (hC : 0<C) : ∃ (I : Type) (f : Fintype I) (d : DecidableEq I)
    (s : @Stage I f d), (s.density : ℝ) < C := by
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num : (3/4:ℝ)<1)).eventually_lt_const hC).exists
  obtain ⟨J, fi, di, s, hs⟩ := density_lift_pow n
  refine ⟨J, fi, di, s, ?_⟩
  have h₁ : (s.density : ℝ) ≤ (((3/4 : ℚ)^n : ℚ) : ℝ) := Rat.cast_le.mpr hs
  exact lt_of_le_of_lt (by norm_num at h₁ ⊢; exact h₁ : (s.density : ℝ) ≤ (3/4:ℝ)^n) hn
end CyclicPack.Stage
