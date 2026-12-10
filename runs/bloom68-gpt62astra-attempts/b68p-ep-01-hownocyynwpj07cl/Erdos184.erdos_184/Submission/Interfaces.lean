import Submission.Base

/-! Combinatorial interfaces for the cycle packing construction. -/
namespace EG184

/-- A collection of disjoint blocks (labelled by natural numbers < `k^3`),
with a separate reservoir for two-edge connections inside a block. -/
structure Blocks (E : Edges) (U T : Finset ℕ) (k : ℕ) where
  S : Finset ℕ
  A : Finset ℕ
  f : ℕ → ℕ
  subT : S ⊆ T
  subU : A ⊆ U
  sep : Disjoint S A
  large : U.card ≤ 32 * S.card
  range : ∀ v ∈ S, f v < k^3
  common : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x = f y →
    k^10 ≤ ((A ∩ nb E x) ∩ nb E y).card

/-- Pool edges provide links between different blocks whose ends avoid `I`. -/
structure Supplies (E : Edges) (U S : Finset ℕ) (f : ℕ → ℕ) (k h : ℕ) where
  I : Finset ℕ
  subS : I ⊆ S
  large : U.card ≤ 1024 * I.card
  P : Edges
  subE : P ⊆ E
  ports : On P (S \ I)
  cap : ∀ x, deg P x ≤ k^8
  enough : ∀ i j, i ≠ j →
    let demand := (I.product I).filter (fun xy => f xy.1 = i ∧ f xy.2 = j ∧ s(xy.1,xy.2) ∈ E)
    let supply := ((S \ I).product (S \ I)).filter (fun xy => f xy.1 = i ∧ f xy.2 = j ∧ s(xy.1,xy.2) ∈ P)
    min demand.card (h * U.card) ≤ supply.card

/-- Dense-neighborhood deletion. The cost is relative to the vertices exhausted, not to the ambient order. -/
def DenseStep (K C : ℕ) : Prop := ∀ (E : Edges) (U T : Finset ℕ) (k : ℕ),
  K ≤ k → k^40 ≤ U.card → T ⊆ U → U.card ≤ 6 * T.card →
  (∀ t ∈ T, nb E t ⊆ U) → (∀ t ∈ T, U.card ≤ k * deg E t) →
  (∀ v : ℕ, s(v,v) ∉ E) →
  ∃ (I : Finset ℕ) (D : Edges), I.Nonempty ∧ I ⊆ T ∧ D ⊆ E ∧
    (∀ x ∈ I, ∀ y, s(x,y) ∈ E → s(x,y) ∈ D) ∧ Sol D (C * I.card)

end EG184
