import Submission.Proof.NearCriticalModels
import Submission.Proof.F160TailCriterion

/-! A single finite bipartite graph has no positive pure-power extremal
asymptotic. The construction and all universal normal-form inputs are proved
in the imported source closure; no original conjecture is assumed. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Erdos713Counterexample

theorem no_positive_power :
    ¬ ∃ α c : ℝ, 0 < c ∧ Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (SimpleGraph.extremalNumber n F160.graph : ℝ))
      (fun n : ℕ => c * (n : ℝ)^α) :=
  F160.Tail.no_positive_power F160Bridge.near_critical_models

theorem not_all_bipartite_positive_power :
    ¬ (∀ (q : ℕ) (G : SimpleGraph (Fin q)),
      G.IsBipartite → 2 ≤ G.edgeFinset.card →
        ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
          Asymptotics.IsEquivalent Filter.atTop
            (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
            (fun n : ℕ => c * (n : ℝ)^α)) :=
  F160.Tail.not_all_bipartite_positive_power F160Bridge.near_critical_models

end Erdos713Counterexample
