import Mathlib
namespace Erdos548.Prefix
open Finset
open scoped Classical
noncomputable section
/-- Random prefix functional interface. -/
structure Law (V : Type*) [Fintype V] [DecidableEq V] where
  P : (Finset V → Prop) → ℚ
  mono : ∀ {f g}, (∀ S, f S → g S) → P f ≤ P g
  ptrue : P (fun _ => True) = 1
  pfalse : P (fun _ => False) = 0
  product : ∀ {f g h : Finset V → Prop}, Monotone f → Monotone g → Monotone h →
    (∀ A B, Disjoint A B → f A → g B → h (A ∪ B)) → P f + P g - 1 ≤ P h
  erase : ∀ f : Finset V → Prop, (∑ x : V, P (fun S => f (S.erase x))) =
    (Fintype.card V + 1 : ℚ) * P f - (if f univ then 1 else 0)
  ins : ∀ f : Finset V → Prop, (∑ x : V, P (fun S => f (insert x S))) =
    (Fintype.card V + 1 : ℚ) * P f - (if f ∅ then 1 else 0)
end
end Erdos548.Prefix
