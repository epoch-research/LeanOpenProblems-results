import Submission.Lower.LowerBound
import Submission.Rooted.Construction

/-!
# Lower-bound integration for the rooted construction words

These wrappers match the word-density convention of the independent upper
bound. They introduce no extra graph, generic-finiteness, or growth premises.
-/

namespace Submission.Lower

open Erdos571.Rooted SimpleGraph

/-- Every balanced model has the uniform all-powers lower bound. -/
theorem balancedModel_lower (M : BalancedModel) :
    ∃ t : ℕ, 0 < t ∧ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ s : ℕ, t ≤ s → ∀ n : ℕ, N ≤ n →
        c * (n : ℝ) ^ (2 - (M.graph.density : ℝ)⁻¹) ≤
          (extremalNumber n (M.graph.power s).toSimpleGraph : ℝ) :=
  rooted_power_lower_bound_density_all M.graph M.coloring M.balanced M.admissible

/-- The exact word-density lower bound, including the empty word and the
length-one densification operation. -/
theorem ofWord_lower (w : List ℕ) :
    ∃ t : ℕ, 0 < t ∧ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ s : ℕ, t ≤ s → ∀ n : ℕ, N ≤ n →
        c * (n : ℝ) ^ (2 - (BalancedModel.wordDensity w : ℝ)⁻¹) ≤
          (extremalNumber n ((BalancedModel.ofWord w).graph.power s).toSimpleGraph : ℝ) := by
  simpa only [BalancedModel.ofWord_density] using balancedModel_lower (BalancedModel.ofWord w)

/-- Exact finite-vertex relabeling for the final extremal-number assembly. -/
theorem ofWord_finGraph_lower (w : List ℕ) :
    ∃ t : ℕ, 0 < t ∧ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ s : ℕ, t ≤ s → ∀ n : ℕ, N ≤ n →
        c * (n : ℝ) ^ (2 - (BalancedModel.wordDensity w : ℝ)⁻¹) ≤
          (extremalNumber n ((BalancedModel.ofWord w).graph.power s).finGraph : ℝ) := by
  simpa only [Graph.extremalNumber_finGraph] using ofWord_lower w

end Submission.Lower
