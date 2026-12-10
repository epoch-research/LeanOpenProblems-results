import Submission.Crossover
import Submission.GraphCase
import Submission.BlockerLift
import Submission.SmallCover

/-!
# Exact reduction of the full conjecture to crossover upper bounds

This file discharges the lower-uniformity induction base by the graph matching
theorem. It does not assert the remaining endpoint estimates. Its equivalence
is a reduction of the conjecture, not a proof of either side.
-/

namespace ErdosMatching
namespace Reduction

open Crossover

/-- The full conjecture in the finite-family model. -/
def FullFormula : Prop :=
  ∀ r, 3 ≤ r → ∀ n k, 0 < k → r * k - 1 ≤ n →
    maximum n r k = max (A r k) (S n r k)

/-- The two unresolved upper bounds at each nontrivial crossover. -/
def EndpointBounds : Prop :=
  ∀ r (hr : 3 ≤ r) k (hk : 3 ≤ k),
    maximum (N r k (by omega) (by omega) - 1) r k ≤ A r k ∧
    maximum (N r k (by omega) (by omega)) r k ≤
      S (N r k (by omega) (by omega)) r k

/-- The original problem has no additional induction-base obligations beyond
these endpoint estimates. Neither side is assumed true by this equivalence. -/
theorem fullFormula_iff_endpointBounds : FullFormula ↔ EndpointBounds := by
  constructor
  · intro h r hr k hk
    have hr0 : 0 < r := by omega
    have hk2 : 2 ≤ k := by omega
    have hN := mul_le_N hr0 hk2
    constructor
    · have heq := h r hr (N r k hr0 hk2 - 1) k (by omega)
        (Nat.sub_le_sub_right hN 1)
      rw [max_eq_left (S_pred_N_le_A hr0 hk2)] at heq
      exact heq.le
    · have heq := h r hr (N r k hr0 hk2) k (by omega)
        ((Nat.sub_le _ _).trans hN)
      rw [max_eq_right (A_le_S_N hr0 hk2)] at heq
      exact heq.le
  · intro h
    have hall : ∀ r, 2 ≤ r → ∀ n k, 0 < k → r * k - 1 ≤ n →
        maximum n r k = max (A r k) (S n r k) := by
      intro r
      induction r using Nat.strong_induction_on with
      | h r ih =>
        intro hr n k hk hn
        by_cases hr2 : r = 2
        · subst r
          exact maximum_graph hk hn
        have hr3 : 3 ≤ r := by omega
        by_cases hk1 : k = 1
        · subst k
          exact maximum_eq_conjectured_one hr3 hn
        by_cases hk2 : k = 2
        · subst k
          simpa [A, S, Nat.mul_comm] using maximum_two hr3 (by omega : 2 * r - 1 ≤ n)
        have hk3 : 3 ≤ k := by omega
        have hlower : ∀ m, (r - 1) * k - 1 ≤ m →
            maximum m (r - 1) k = max (A (r - 1) k) (S m (r - 1) k) := by
          intro m hm
          exact ih (r - 1) (by omega) (by omega) m k hk hm
        exact (two_endpoint_reduction hr3 (by omega) hlower).mpr (h r hr3 k hk3) n hn
    intro r hr n k hk hn
    exact hall r (by omega) n k hk hn

end Reduction
end ErdosMatching
