import Submission.CFSLocalApproximation24
import Submission.CFSOuter17
import Submission.CFSHundred

/-!
# The unconditional CFS order approximation

The local reservoir and path closure, the sparse-cut partition, and the
finite-order cutoff are now composed.  The resulting order approximation is
an actual finite original-edge packing theorem with an absolute paid constant.
The second theorem records the fixed one-hundred-round form used by the global
owned-spoke construction.
-/

namespace CFSTheorem24

open SimpleGraph

universe u

/-- Every finite graph has an exact partial cycle-and-edge decomposition with
at most `K*n` paid pieces and at most `n^(19/10)` residual edges, for one
nonnegative absolute constant `K`. No decomposition or routing premise remains. -/
theorem exists_orderApproximation :
    ∃ K : ℝ, 0 ≤ K ∧ CFSApproximation.OrderApproximation.{u} K ((1 : ℝ) / 10) := by
  apply CFSApproximation.exists_orderApproximation_of_expander_packing (K := 1)
  intro W inst H m hm hn hexp
  simpa only [one_mul] using
    CFSLocalApproximation24.exists_packing_of_expands H m hm hn hexp

open Classical in
/-- A single absolute linear paid constant works for the fixed-round
contraction on every graph above the fixed degree-scale threshold. -/
theorem exists_hundred_round_constant :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (D : ℝ),
        (30 : ℝ) ^ (81920 : ℕ) ≤ D →
        (G.edgeFinset.card : ℝ) ≤ Fintype.card V * D ^ (32 : ℕ) →
        ∃ P : CFSApproximation.Packing G,
          (P.pieces.card : ℝ) ≤ C * Fintype.card V ∧
          (P.residual.edgeFinset.card : ℝ) ≤
            Fintype.card V * D ^ ((1 : ℝ) / 1024) := by
  obtain ⟨K, hK, happrox⟩ := exists_orderApproximation.{u}
  refine ⟨100 * (1 + 2 * K), by positivity, ?_⟩
  intro V inst G D hD hm
  exact happrox.hundred_rounds hK G hD hm

open Classical in
/-- The same unconditional fixed-round conclusion with a maximum-degree input. -/
theorem exists_hundred_round_constant_of_maxDegree :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (D : ℝ),
        (30 : ℝ) ^ (81920 : ℕ) ≤ D →
        (G.maxDegree : ℝ) ≤ D ^ (32 : ℕ) →
        ∃ P : CFSApproximation.Packing G,
          (P.pieces.card : ℝ) ≤ C * Fintype.card V ∧
          (P.residual.edgeFinset.card : ℝ) ≤
            Fintype.card V * D ^ ((1 : ℝ) / 1024) := by
  obtain ⟨K, hK, happrox⟩ := exists_orderApproximation.{u}
  refine ⟨100 * (1 + 2 * K), by positivity, ?_⟩
  intro V inst G D hD hmax
  exact happrox.hundred_rounds_of_maxDegree hK G hD hmax

end CFSTheorem24
