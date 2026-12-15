import Submission.Packing
import Submission.CutDense

/-! Interfaces for the crossing-edge reduction and its two applications. -/

namespace Erdos184

open SimpleGraph CutDense

universe u

/-- A cluster-by-cluster reduction of the working edges `F`, using routes in `H`.
The kept vertices are those outside the clusters, the ports, and one center per cluster. -/
def CrossingPrinciple : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (F H : SimpleGraph V)
    (s C B : Finset V) (P : Finpartition C) (α Λ : ℝ) (L D T b M : ℕ),
    On F s → C ⊆ s → B ⊆ C →
    (∀ W ∈ P.parts, ∀ ⦃v w⦄, v ∈ W → w ∈ W → ¬F.Adj v w) →
    (∀ W ∈ P.parts, (W \ B).Nonempty ∧ D ≤ W.card / 4 ∧
      IsCutDense H α W ∧ Λ ≤ α * (W.card : ℝ) ∧ crossEdges F W (s \ W) ≤ M) →
    (∀ v ∈ C \ B, degreeIn F s v ≤ D) →
    0 < α → 8 ≤ α * (L : ℝ) → 0 < b → 0 < T →
    (D : ℝ) + 2 * T ≤ Λ / 8 →
    (B.card : ℝ) + 2 * b + (b : ℝ) * ((L : ℝ) + 1) + (M : ℝ) * L / T ≤ Λ / 8 →
    ∃ (s' : Finset V) (R : SimpleGraph V), s' ⊆ s ∧ On R s' ∧
      s'.card = (s \ C).card + B.card + P.parts.card ∧ edgeCount R ≤ edgeCount F ∧
      ∀ k : ℝ, Packed R k →
        ∃ U ≤ H, On U C ∧ Disjoint F U ∧
          (∀ ⦃v w⦄, U.Adj v w → ∃ W ∈ P.parts, v ∈ W ∧ w ∈ W) ∧
          (∀ v, degreeIn U s v ≤ D + 2 * T) ∧
          Packed (F ⊔ U) (k + (C.card : ℝ) + (P.parts.card : ℝ) * M / b)

/-- A crude bound with exponent just above one. -/
def SmallPowerBound : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (s : Finset V), On G s →
      Packed G (K * (s.card : ℝ) ^ (101 / 100 : ℝ))

/-- The linear bound for inputs whose minimum degree is very close to linear. -/
def HighMinBound : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (s : Finset V), On G s →
      (∀ v ∈ s, (s.card : ℝ) ^ (999 / 1000 : ℝ) ≤ (degreeIn G s v : ℝ)) →
      Packed G (K * (s.card : ℝ))

/-- Local density reduction whose cost is proportional to the vertex mass retired. -/
def CompactPrinciple : Prop :=
  ∃ (J : ℕ) (K : ℝ), 0 ≤ K ∧
    ∀ j ≥ J, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (s : Finset V),
      On G s →
      (2 : ℝ)^j + 1 ≤ (s.card : ℝ) →
      (s.card : ℝ) ≤ 3 * (2 : ℝ)^j * ((j : ℝ) + 1)^4 →
      (2 : ℝ)^j * (s.card : ℝ) / 2 ≤ (edgeCount G : ℝ) →
      ∃ (s' : Finset V) (R : SimpleGraph V), s' ⊆ s ∧ On R s' ∧
        (edgeCount R : ℝ) ≤ (2 : ℝ)^j * (s'.card : ℝ) ∧
        ∀ k : ℝ, Packed R k → Packed G (k + K * ((s.card : ℝ) - s'.card))

end Erdos184
