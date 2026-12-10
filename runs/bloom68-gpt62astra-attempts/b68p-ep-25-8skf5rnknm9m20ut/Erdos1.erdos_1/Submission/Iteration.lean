import Submission.OddBlock
import Submission.CyclicDet
import Submission.BlockLift

/-!
# Iterating the odd block

The determinant cost per iteration can be made arbitrarily close to one,
while the common column sum always increases by a factor of `3/2`.
-/

namespace Erdos1.Construction

open Matrix Filter Topology

private theorem cheap_block (m : ℕ) : ∃ r : ℕ, (cyc (2*r+1)).det ^ m < 9/8 := by
  have ht : Tendsto (fun r : ℕ => ((1/2 : ℚ)^2)^r) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h := ((tendsto_const_nhds (x := (1 : ℚ))).add (ht.mul_const (1/2))).pow m
  obtain ⟨r, hr⟩ := (h.eventually_lt_const (show (1 + 0 * (1/2) : ℚ)^m < 9/8 by norm_num)).exists
  exact ⟨r, by simpa only [cyc_det, pow_succ, pow_mul] using hr⟩

/-- After `n` iterations the square matrix still has no short nonzero
lattice vector, but its determinant divided by its column sum is small. -/
theorem iterated (n : ℕ) : ∃ (m : ℕ) (B : Matrix (Fin m) (Fin m) ℚ) (c : ℚ),
    2 ≤ m ∧ CubeOK B ∧ ColSum B c ∧ 0 < c ∧ 0 < B.det ∧
      B.det ≤ (3/4 : ℚ)^n * c := by
  induction n with
  | zero =>
    refine ⟨2, 1, 1, le_rfl, ?_, ?_, by norm_num, by simp, by simp⟩
    · intro z hz
      funext i
      apply Int.abs_lt_one_iff.mp
      have hi : |(z i : ℚ)| < 1 := by simpa only [one_mulVec] using hz i
      exact_mod_cast hi
    · intro j
      simp [one_apply]
  | succ n ih =>
    obtain ⟨m, B, c, hm, hB, hBc, hc, hdet, hratio⟩ := ih
    obtain ⟨r, hr⟩ := cheap_block m
    obtain ⟨D, hD, hDc, hDd⟩ := blockLift B hB hBc (cyc (2*r+1)) (cyc_colSum r) (cyc_cube r)
    have hF : 0 < (cyc (2*r+1)).det := by rw [cyc_det]; positivity
    refine ⟨m * (2*r+1), D, 3/2*c, hm.trans (Nat.le_mul_of_pos_right _ (by omega)),
      hD, hDc, by positivity, hDd ▸ mul_pos (pow_pos hF _) hdet, ?_⟩
    calc D.det = (cyc (2*r+1)).det^m * B.det := hDd
      _ ≤ (9/8) * ((3/4 : ℚ)^n * c) := mul_le_mul hr.le hratio hdet.le (by norm_num)
      _ = (3/4 : ℚ)^(n+1) * (3/2*c) := by ring

end Erdos1.Construction
