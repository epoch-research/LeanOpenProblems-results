import Submission.Fits
import Submission.CostWeight

/-! # Interfaces for the density and rotation reductions -/
namespace EG
open SimpleGraph
open scoped Classical
universe u

/-- Linear cost for bipartite graphs. -/
def BipBound (B : ℕ) : Prop := ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (c : V → Bool),
  (∀ x y, G.Adj x y → c x ≠ c y) → Fits G (B * Fintype.card V)

/-- One-step saturation at a sublinear power threshold, on at least `1/K` of the marks. -/
def MarkedBound (a : ℝ) (A K : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (T : Finset V),
    (∀ v, (Fintype.card V : ℝ) ^ a ≤ G.degree v) → Fintype.card V ≤ 8 * T.card →
    ∃ (P : SimpleGraph V) (X : Finset V), P ≤ G ∧ X ⊆ T ∧ T.card ≤ K * X.card ∧
      (∀ x ∈ X, ∀ y, G.Adj x y → P.Adj x y) ∧ Fits P (A * Fintype.card V)

/-- A graph with no heavy cycle admits an operation paid for by vertices retired. -/
def LightPeel (a : ℝ) (C : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V),
    (∀ (v : V) (p : G.Walk v v), p.IsCycle →
       (∑ x ∈ p.support.toFinset, wt a (G.degree x)) < 1) →
    ∃ (P : SimpleGraph V) (X : Finset V), P ≤ G ∧ X.Nonempty ∧
      (∀ x ∈ X, ∀ y, G.Adj x y → P.Adj x y) ∧ Fits P (C * X.card)

end EG
