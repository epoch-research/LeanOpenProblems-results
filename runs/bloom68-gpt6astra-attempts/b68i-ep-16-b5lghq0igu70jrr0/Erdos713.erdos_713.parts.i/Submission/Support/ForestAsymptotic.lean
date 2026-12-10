import Submission.Support.ForestLinearBound
import Submission.Support.FiniteBoundaryAsymptotic

/-!
# Unconditional linear asymptotics for every finite forest

For every finite acyclic graph with at least two edges, connected or not,
`extremalNumber n F ~ c * n` for some `1 / 2 ≤ c ≤ |V(F)| - 2`.
Isolated vertices are allowed. Thus the power-law conclusion in Erdős problem
713 holds for all finite forests, with exponent `α = 1`.

The upper bound is the verified elementary forest bound. Convergence follows
from the finite-boundary replication theorem, not from superadditivity of the
extremal sequence. No connectedness or disjoint-union closure is assumed.
This file and its proof dependencies do not import `Submission.Spec`.
-/

namespace Erdos713

open Filter SimpleGraph
open scoped Classical Topology

/-- Every finite forest with at least two edges has a positive limiting extremal
ratio and is asymptotic to the corresponding linear function. This includes
arbitrary disconnected forests and forests with isolated vertices. -/
theorem forest_extremalNumber_linear_limit {V : Type*} [Fintype V]
    (F : SimpleGraph V) (hF : F.IsAcyclic) (hedges : 2 ≤ F.edgeFinset.card) :
    ∃ c : ℝ, (1 / 2 : ℝ) ≤ c ∧ c ≤ (Fintype.card V : ℝ) - 2 ∧
      Tendsto (fun n : ℕ => (extremalNumber n F : ℝ) / (n : ℝ)) atTop (𝓝 c) ∧
      Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (extremalNumber n F : ℝ))
        (fun n : ℕ => c * (n : ℝ)) := by
  have hq : 2 ≤ Fintype.card V := by
    by_contra! hq
    have hcard := F.card_edgeFinset_le_card_choose_two
    rw [Nat.choose_eq_zero_of_lt hq] at hcard
    omega
  apply extremalNumber_linear_limit_of_eventually_le F hedges
  apply Eventually.of_forall
  intro n
  simpa only [Nat.cast_sub hq, Nat.cast_ofNat] using forest_extremalNumber_le_real F hF n

/-- The positive linear asymptotic for all finite forests with at least two
edges. There is no connectedness or eventual-bound hypothesis. -/
theorem forest_extremalNumber_linear_asymptotic {V : Type*} [Fintype V]
    (F : SimpleGraph V) (hF : F.IsAcyclic) (hedges : 2 ≤ F.edgeFinset.card) :
    ∃ c : ℝ, 0 < c ∧ Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n F : ℝ))
      (fun n : ℕ => c * (n : ℝ)) := by
  obtain ⟨c, hc, _, _, heq⟩ := forest_extremalNumber_linear_limit F hF hedges
  exact ⟨c, lt_of_lt_of_le (by norm_num) hc, heq⟩

/-- The original power-law conclusion for forests, taking the exponent `1`. -/
theorem forest_extremalNumber_power_asymptotic {V : Type*} [Fintype V]
    (F : SimpleGraph V) (hF : F.IsAcyclic) (hedges : 2 ≤ F.edgeFinset.card) :
    ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
      Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (extremalNumber n F : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ α) := by
  obtain ⟨c, hc, heq⟩ := forest_extremalNumber_linear_asymptotic F hF hedges
  refine ⟨1, c, by norm_num, hc, ?_⟩
  simpa only [Real.rpow_one] using heq

/-- The fully proved forest case of Erdős problem 713 on `Fin q`. -/
theorem erdos_713_forest_case :
    ∀ (q : ℕ) (F : SimpleGraph (Fin q)), F.IsAcyclic → 2 ≤ F.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
        Asymptotics.IsEquivalent atTop
          (fun n : ℕ => (extremalNumber n F : ℝ))
          (fun n : ℕ => c * (n : ℝ) ^ α) := by
  intro q F hF hedges
  exact forest_extremalNumber_power_asymptotic F hF hedges

/-- In particular, the requested disconnected-forest case. Multiple nontrivial
components and isolated vertices are both permitted. -/
theorem erdos_713_disconnected_forest_case :
    ∀ (q : ℕ) (F : SimpleGraph (Fin q)), ¬ F.Connected → F.IsAcyclic →
      2 ≤ F.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
        Asymptotics.IsEquivalent atTop
          (fun n : ℕ => (extremalNumber n F : ℝ))
          (fun n : ℕ => c * (n : ℝ) ^ α) := by
  intro q F _ hF hedges
  exact forest_extremalNumber_power_asymptotic F hF hedges

end Erdos713
