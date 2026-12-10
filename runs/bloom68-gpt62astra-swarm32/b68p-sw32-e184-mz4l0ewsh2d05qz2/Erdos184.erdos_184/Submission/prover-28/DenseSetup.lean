import FormalConjecturesUtil

/-! # Interfaces for the semidense cluster setup. -/
open SimpleGraph
open scoped Classical

namespace Erdos184Aux

/-- The internal reservoir robustly links the eligible ports in the same block.
The forbidden edges are internal to the reservoir. Previously used port edges
are excluded by putting their reservoir ends in `W`. -/
def HasReservoir {V K : Type*} (G : SimpleGraph V) (c : V → K)
    (ports U : Finset V) (s e ℓ : ℕ) : Prop :=
  ∀ ⦃x y : V⦄, x ∈ ports → y ∈ ports → c x = c y →
    ∀ (W : Finset V) (F : Finset (Sym2 V)),
      W.card ≤ s → F.card ≤ e → (∀ a ∈ F, ∀ z ∈ a, z ∈ U) →
      ∃ p : G.Walk x y, p.IsPath ∧ p.length ≤ ℓ ∧
        (∀ v ∈ p.support, v ≠ x → v ≠ y → v ∈ U ∧ v ∉ W) ∧
        (∀ a ∈ p.edges, ∃ z ∈ a, z ∈ U) ∧ Disjoint p.edges.toFinset F

/-- The normalized parameter expected before and after routing. -/
def DenseScale (n q : ℕ) : Prop := 2 ^ 101 ≤ q ∧ q ^ 100 ≤ n ∧ n ≤ q ^ 101

/-- Output of the cut-splitting, layer-expansion, and small-reservoir steps. -/
structure DenseSetup {V : Type*} (G : SimpleGraph V) [Fintype V] (A : Finset V) (q : ℕ) where
  block : V → Fin (q ^ 5)
  ports : Finset V
  reservoir : Finset V
  eligible : ports ⊆ A
  many : Fintype.card V ≤ 12 * ports.card
  disj : Disjoint ports reservoir
  route : HasReservoir G block ports reservoir (q ^ 69) (q ^ 135) (q ^ 27)

end Erdos184Aux
