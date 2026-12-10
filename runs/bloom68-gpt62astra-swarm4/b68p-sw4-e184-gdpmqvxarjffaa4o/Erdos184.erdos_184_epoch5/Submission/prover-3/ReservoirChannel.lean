import FormalConjecturesUtil

/-! A routing channel in the auxiliary graph. -/

open SimpleGraph
namespace Erdos184.Highmin

open scoped Classical in
def Channel {V : Type*} (J : SimpleGraph V) (C D : Finset V) (k : ℕ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∃ p : J.Walk x y, p.length ≤ k ^ 9 ∧
    ∀ z ∈ p.support, z = x ∨ z = y ∨ z ∈ D

end Erdos184.Highmin
