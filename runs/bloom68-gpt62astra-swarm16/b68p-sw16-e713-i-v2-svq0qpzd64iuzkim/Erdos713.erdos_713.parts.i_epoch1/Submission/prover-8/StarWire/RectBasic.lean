import Mathlib

/-! Basic finite rectangular incidence notation for four-leaf wires. -/

namespace Erdos713.WireRect
open Finset Fintype Classical
open scoped BigOperators

variable {X Y : Type*}

noncomputable def nbr (R : X → Y → Prop) (B : Finset Y) (x : X) : Finset Y :=
  B.filter (R x)

noncomputable def deg (R : X → Y → Prop) (B : Finset Y) (x : X) : ℕ :=
  (nbr R B x).card

def tr (R : X → Y → Prop) : Y → X → Prop := fun y x => R x y

noncomputable def edges (R : X → Y → Prop) (A : Finset X) (B : Finset Y) : ℕ :=
  ∑ x ∈ A, deg R B x

noncomputable def cd (R : X → Y → Prop) (B : Finset Y) (x z : X) : ℕ :=
  #(B.filter fun y => R x y ∧ R z y)

/-- An arm is ordered from the outside vertex `u` on the first shore to `v` on the second;
`j` belongs to the first shore and `i` to the second. -/
def IsArm (R : X → Y → Prop) (u : X) (i : Y) (j : X) (v : Y) : Prop :=
  u ≠ j ∧ i ≠ v ∧ R u i ∧ R j i ∧ R j v

noncomputable def countArms (A : Finset X) (B : Finset Y) (p : X → Y → X → Y → Prop) : ℕ :=
  ∑ u ∈ A, ∑ v ∈ B, ∑ i ∈ B, #(A.filter fun j => p u i j v)

/-- Take codegrees inside the restricted rectangle (all thresholds are strict). -/
noncomputable def lowArms (R : X → Y → Prop) (A : Finset X) (B : Finset Y) (r s : ℝ) : ℕ :=
  countArms A B (fun u i j v => IsArm R u i j v ∧ (cd R B u j : ℝ) < r ∧ (cd (tr R) A i v : ℝ) < s)

end Erdos713.WireRect
