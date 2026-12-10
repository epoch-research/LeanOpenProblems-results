import Submission.Wind.Results

open SimpleGraph Finset Filter
open scoped Classical
namespace EGSolve
universe u
abbrev Budget {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ D : Finset G.Subgraph, (∀ H ∈ D, EG184Reduction.Piece H.coe) ∧ G.IsDecomposition D ∧ D.card ≤ k

noncomputable def weight (d : ℕ) : ℝ := 1 / (((d:ℝ)+1)*(Real.log ((d:ℝ)+2))^2)

/-- A dense marked core admits a cheap purchase covering all edges inside a positive fraction of the marks. -/
def DenseInput : Prop := ∃ (C n₀ : ℕ), 0 < C ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
  (U : Finset V), n₀ ≤ Fintype.card V → Fintype.card V ≤ 6*U.card →
  (∀ v, (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)*(Real.log (Fintype.card V : ℝ))^4) →
  ∃ (T : Finset V) (P : SimpleGraph V), T ⊆ U ∧ U.card ≤ C*T.card ∧ P ≤ G ∧
    (∀ ⦃x y⦄, x ∈ T → y ∈ T → G.Adj x y → P.Adj x y) ∧ Budget P (C*Fintype.card V)

/-- Alternative to a heavy simple cycle. `X` supports the full stars of `S`. -/
def LightSet {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ S X : Finset V, S.Nonempty ∧ S ⊆ X ∧ X.card ≤ 3*S.card ∧
    (∀ ⦃x y⦄, x ∈ S → G.Adj x y → y ∈ X) ∧ ∑ v ∈ S, weight (G.degree v) < 1

/-- A cycle of enough weight to pay one part. -/
def Heavy {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ 1 ≤ ∑ x ∈ p.support.toFinset, weight (G.degree x)

/-- A purchase clears all edges incident to a nonempty set. -/
def Retire {V : Type*} [Fintype V] (G : SimpleGraph V) (c : ℕ) : Prop :=
  ∃ (T : Finset V) (P : SimpleGraph V), T.Nonempty ∧ P ≤ G ∧
    (∀ ⦃x y⦄, x ∈ T → G.Adj x y → P.Adj x y) ∧ Budget P (c*T.card)

end EGSolve
