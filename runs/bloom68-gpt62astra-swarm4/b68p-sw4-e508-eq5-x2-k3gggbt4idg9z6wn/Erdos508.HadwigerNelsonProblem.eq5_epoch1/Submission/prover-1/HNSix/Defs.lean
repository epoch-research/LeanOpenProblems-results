import Mathlib

namespace HNSix
open Set Metric

abbrev Hue := Fin 5

/-- The only topological property of a color phase used below. -/
def IsFiveCover (F : Hue → Set ℂ) : Prop :=
  (∀ i, closure (interior (F i)) = F i) ∧
  (∀ z, ∃ i, z ∈ F i) ∧
  ∀ i, ∀ x ∈ interior (F i), ∀ y ∈ F i, dist x y ≠ 1

/-- An open two-label disk can be found at a unit neighbor of the center. -/
def Weak (F : Hue → Set ℂ) (x : ℂ) (a b : Hue) : Prop :=
  a ≠ b ∧ x ∈ F a ∧ x ∈ F b ∧ ∃ y : ℂ, dist y x = 1 ∧
    ∀ i, y ∈ F i → i = a ∨ i = b

/-- An exact fourfold with its two weak diagonals. The fifth hue is outside. -/
def HasMatch (F : Hue → Set ℂ) (x : ℂ) : Prop :=
  ∃ e : Equiv.Perm Hue, (∀ i, x ∈ F (e i) ↔ i ≠ 4) ∧
    ∀ i j, Weak F x (e i) (e j) ↔
      ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨ (i=2 ∧ j=3) ∨ (i=3 ∧ j=2))

end HNSix
