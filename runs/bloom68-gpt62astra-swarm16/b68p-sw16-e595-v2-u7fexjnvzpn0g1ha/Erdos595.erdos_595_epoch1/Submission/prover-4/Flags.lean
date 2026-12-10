import FormalConjecturesUtil

/-! # The coarse flag configuration required by the branch graph -/
namespace Erdos595Aux
universe u
def FlagArrow (J : Type u) [LT J] (H : SimpleGraph J) : Prop :=
  ∀ d : J → Set J → Set J → ℕ, ∃ (j h : J) (P Q S : Set J), j < h ∧ j ∈ P ∧ h ∈ P ∧ j ∈ S ∧
    (∀ w, w ∈ P → w ∈ Q → H.Adj w j) ∧ (∀ w, w ∈ P → w ∈ S → H.Adj w h) ∧
    (∀ w, w ∈ S → w ∈ Q → H.Adj w j) ∧ d j P Q = d h P S ∧ d h P S = d j S Q
end Erdos595Aux
