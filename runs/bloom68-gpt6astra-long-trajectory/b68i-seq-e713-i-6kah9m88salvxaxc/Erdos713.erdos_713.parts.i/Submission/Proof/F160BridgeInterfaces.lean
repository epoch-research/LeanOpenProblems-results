import Submission.Proof.ModelFiniteEndpoint

/-! Proposition-only interfaces for the R140 composition. None is asserted here.
All physical carriers include their original isolates. These are explicit
hypotheses of intermediate lemmas until the universal construction supplies them.
No original problem theorem is imported or referenced. -/
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped Classical
namespace F160Bridge
noncomputable section

/-- Density-free bounded-degree approximation, to be constructed from the
threshold, active/inactive, mixed-ledger, and paid-cleanup theorems. -/
def BoundedCleanNormalForm : Prop :=
  ∀ D ε ζ : ℝ, 0 < D → 0 < ε → 0 < ζ →
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        N ≤ Fintype.card V → F160.graph.Free G →
        (∀ x, (G.degree x : ℝ) ≤ D * Real.sqrt (Fintype.card V)) →
        ∃ J B : SimpleGraph V, J ≤ G ∧
          (G.edgeFinset.card : ℝ) - (J.edgeFinset.card : ℝ) ≤
            ε * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) ∧
          ActualContext.LocallyClustered J B ∧
          ActualContext.RankBound J B 10 ∧ Density160.Clean J B ∧
          (ModelAudit.X J B : ℝ) ≤ ζ * (Fintype.card V : ℝ)^2

/-- Accuracy-dependent actual full-three models, on every sufficiently large
order divisible by three. This definition supplies no existence theorem. -/
def NearCriticalModels : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 1 ≤ N ∧
    ∀ n : ℕ, N ≤ n → 3 ∣ n →
      ∀ G : SimpleGraph (Fin n), F160.graph.Free G →
        (Real.sqrt 3 / 2 - δ) * (n : ℝ)^(3/2 : ℝ) ≤
          (G.edgeFinset.card : ℝ) →
        ∃ (Z : SimpleGraph (Fin (n / 3))) (M : Finite713.SpanningThreeModel G Z),
          (G.edgeFinset.card : ℝ) ≤ (M.graph.edgeFinset.card : ℝ) +
            η * (n : ℝ)^(3/2 : ℝ) ∧
          (BoundaryCriterionDepFanoWeakPair.Xi Z : ℝ) ≤
            η * ((n / 3 : ℕ) : ℝ)^2

end
end F160Bridge
