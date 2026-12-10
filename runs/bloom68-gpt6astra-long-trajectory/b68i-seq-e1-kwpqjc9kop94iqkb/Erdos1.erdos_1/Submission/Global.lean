import Submission.GlobalProduct

/-!
# Global algebraic assembly of arbitrarily small charge-gap lattices

The only local input is the near-half parity-block hypothesis, passed as an
explicit parameter. This module does not import a local block construction or
the original specification.
-/

namespace Erdos1Disproof

/-- Near-half parity blocks give positive-dimensional finite-index lattices
of arbitrarily small normalized index, whose nonzero ternary vectors all have
absolute total charge at least two. -/
theorem exists_small_gap_lattice
    (blocks : ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, 0 < d ∧
      ∃ B : ParityBlock d, 2 * latticeDensity B.lattice < 1 + δ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧ ∃ P : AddSubgroup (Fin d → ℤ),
      P.FiniteIndex ∧ HasChargeGap P ∧ latticeDensity P < ε := by
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 / 3 : ℝ) < 1)
  obtain ⟨d, hd, P, hfinite, hgap, hD⟩ :=
    Global.exists_dyadic_product blocks (J + 1) (Nat.succ_pos J)
  refine ⟨d, hd, P, hfinite, hgap, ?_⟩
  calc
    latticeDensity P < (2 / 3 : ℝ) ^ (J + 1) := hD
    _ ≤ (2 / 3 : ℝ) ^ J := by
      rw [pow_succ]
      have hnonneg : 0 ≤ (2 / 3 : ℝ) ^ J := by positivity
      nlinarith
    _ < ε := hJ

end Erdos1Disproof
