import Submission.HarmonicExtraction
import Submission.CubicDescent

/-! The cubic obstruction excludes a common factorial-pivot branch. -/

namespace Erdos672.Reduction

/-- A common rational cubic branch is impossible once there is room for the
harmonic extraction. This does not assert that all prime pivots coincide. -/
theorem no_cubic_branch {k r n d : ℕ} (hk : 12 ≤ k) (hr : r < k)
    (hn : 0 < n) (hd : 0 < d) :
    ¬ (∀ i < k, i ≠ r → ∃ x : ℚ,
      (n : ℚ) + i * d = (Nat.dist i r : ℚ) * x ^ 3) := by
  intro hpow
  obtain ⟨a, b, c, ha, hab, _, he⟩ := branch_extract_three hk hr hn hd hpow
  have hb : b ≠ 0 := by
    intro hb
    rw [hb] at hab
    norm_num at hab
    linarith
  obtain ⟨hab', _⟩ := CubicDescent.three_cubes_eq_of_middle_ne_zero a b c hb he
  rw [hab'] at hab
  exact lt_irrefl _ hab

end Erdos672.Reduction
