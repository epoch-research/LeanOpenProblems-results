import Submission.SquareDescent
import Submission.HarmonicExtraction

/-! The square obstruction excludes common factorial-pivot branches. -/

namespace Erdos672.Reduction

/-- A common rational square branch is impossible at length at least 24. -/
theorem no_square_branch {k r n d : ℕ} (hk : 24 ≤ k) (hr : r < k)
    (hn : 0 < n) (hd : 0 < d) :
    ¬ (∀ i < k, i ≠ r → ∃ x : ℚ,
      (n : ℚ) + i * d = (Nat.dist i r : ℚ) * x ^ 2) := by
  intro hpow
  obtain ⟨a, b, c, e, _, hab, _, _, habc, hbce⟩ :=
    branch_extract_four hk hr hn hd hpow
  obtain ⟨heq, _, _⟩ := SquareDescent.no4squaresAP a b c e (by linarith) (by linarith)
  exact (ne_of_lt hab) heq

/-- The same exclusion holds for every even power exponent. -/
theorem no_even_power_branch {k r n d l : ℕ} (hk : 24 ≤ k) (hr : r < k)
    (hn : 0 < n) (hd : 0 < d) (hl : Even l) :
    ¬ (∀ i < k, i ≠ r → ∃ x : ℚ,
      (n : ℚ) + i * d = (Nat.dist i r : ℚ) * x ^ l) := by
  obtain ⟨m, rfl⟩ := hl
  intro hpow
  apply no_square_branch hk hr hn hd
  intro i hi hir
  obtain ⟨x, hx⟩ := hpow i hi hir
  refine ⟨x ^ m, ?_⟩
  simpa [pow_two, pow_add] using hx

end Erdos672.Reduction
