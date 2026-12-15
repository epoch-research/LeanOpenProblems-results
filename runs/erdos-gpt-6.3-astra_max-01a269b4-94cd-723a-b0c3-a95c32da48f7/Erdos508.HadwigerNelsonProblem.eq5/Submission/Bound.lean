import Mathlib

/-!
# Boundary graphs for a five set closed cover

There are two graphs of interest at a point. The first records which two-color
interfaces accumulate there, and the second records pairs sharing a nontrivial
connected set through the point.
-/

namespace HN
open Set

abbrev C := Fin 5
abbrev Cover := C → Set ℂ

/-- Points in at least three sets. -/
def triple (S : Cover) : Set ℂ :=
  {x | ∃ a b c : C, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ x ∈ S a ∧ x ∈ S b ∧ x ∈ S c}

/-- Closure of the pure two-color interface. -/
def germ (S : Cover) (x : ℂ) (i j : C) : Prop :=
  x ∈ closure ((S i ∩ S j) \ triple S)

/-- A continuum of shared boundary through the point. -/
def link (S : Cover) (x : ℂ) (i j : C) : Prop :=
  ∃ K : Set ℂ, IsPreconnected K ∧ K ⊆ S i ∩ S j ∧ x ∈ K ∧ ∃ y ∈ K, y ≠ x

/-- Testing for a forest by exactness of arbitrary edge weights. -/
def Exact (R : C → C → Prop) : Prop :=
  ∀ w : C → C → ℤ, (∀ i j, w i j = -w j i) →
    ∃ p : C → ℤ, ∀ i j, R i j → w i j = p j - p i

end HN
