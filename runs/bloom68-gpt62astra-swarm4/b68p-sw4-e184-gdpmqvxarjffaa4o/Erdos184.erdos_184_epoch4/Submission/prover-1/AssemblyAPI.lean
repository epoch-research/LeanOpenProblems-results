import Submission.Retirement

/-! # Interfaces between the graph decompositions and the counting argument -/

namespace Erdos184
universe u
open SimpleGraph

open scoped Classical in
def PacketStep (c r D : ℕ) : Prop := ∀ {V : Type u} [Fintype V] (F : SimpleGraph V)
    (A : Finset V) (d : V → ℕ), F.support ⊆ (A : Set V) →
    (∀ x ∈ A, F.degree x ≤ d x) → (∀ x ∈ A, 16 ≤ d x) →
    ∃ (P : SimpleGraph V) (T : Finset (Finset V)) (band : Finset V → ℕ),
      P ≤ F ∧ CostLE P (c * A.card) ∧
      (∀ Q ∈ T, Q ⊆ A) ∧ (T : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ Q ∈ T, ∀ R ∈ T, Q ≠ R → ∀ x ∈ Q, ∀ y ∈ R, ¬ (F \ P).Adj x y) ∧
      A.card ≤ r * (∑ Q ∈ T, Q.card) ∧
      ∀ Q ∈ T, Q.card ≤ D * (2 ^ (band Q + 1)) ^ 99 ∧
        ∀ x ∈ Q, 4 * 2^(100 * band Q) ≤ d x

open scoped Classical in
def BandStep (D a b : ℕ) : Prop := ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
    (T : Finset (Finset V)) (Z : Finset V) (j : ℕ),
    (T : Set (Finset V)).PairwiseDisjoint id →
    (∀ Q ∈ T, Disjoint Q Z ∧ Q.card ≤ D * (2 ^ (j + 1)) ^ 99 ∧
      ∀ x ∈ Q, 4 * 2^(100*j) ≤ ((G.neighborFinset x) ∩ Z).card) →
    ∃ (P : SimpleGraph V) (extra : ℕ),
      P ≤ G ∧ CostLE P (a * (∑ Q ∈ T, Q.card) + extra) ∧
      2^j * extra ≤ b * Z.card * (j+1)^2 ∧
      ∀ Q ∈ T, ∀ x ∈ Q, ∀ y ∈ Q, G.Adj x y → P.Adj x y

end Erdos184
