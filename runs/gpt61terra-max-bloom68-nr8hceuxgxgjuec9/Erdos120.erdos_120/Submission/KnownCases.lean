import Submission.Reductions
import Submission.SlowDecay
import Submission.Erdos120Partial

/-!
Known cases of Erdős 120. These results do not settle the conjecture.
-/

open Set Filter Topology

namespace Erdos120

/-- An affine image of a slowly decaying positive null sequence suffices. -/
theorem for_contains_slow_decay {A : Set ℝ} (f : ℕ → ℝ)
    (hpos : ∀ n, 0 < f n)
    (hzero : Tendsto f atTop (𝓝 0))
    (hratio : Tendsto (fun n => f (n + 1) / f n) atTop (𝓝 1))
    {u v : ℝ} (hu : u ≠ 0)
    (hsub : (fun x : ℝ => u * x + v) '' range f ⊆ A) : Erdos120For A := by
  apply Reduction.pattern_mono hsub
  exact (Reduction.affine_pattern_iff (range f) hu).mpr
    (SlowDecay.erdos120_for_slow_decay f hpos hzero hratio)

/-- A universal pattern cannot contain any affine harmonic sequence. -/
theorem universal_excludes_affine_harmonic {A : Set ℝ}
    (h : ¬ Erdos120For A) {u v : ℝ} (hu : u ≠ 0) :
    ¬ (fun x : ℝ => u * x + v) ''
      range (fun n : ℕ => 1 / ((n : ℝ) + 1)) ⊆ A := by
  intro hsub
  apply h
  exact Reduction.pattern_mono hsub
    ((Reduction.affine_pattern_iff _ hu).mpr SlowDecay.harmonic_avoidable)

#print axioms for_contains_slow_decay
#print axioms universal_excludes_affine_harmonic

end Erdos120
