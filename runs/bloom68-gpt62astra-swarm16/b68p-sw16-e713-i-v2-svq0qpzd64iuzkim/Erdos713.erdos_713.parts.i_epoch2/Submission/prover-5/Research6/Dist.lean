import FormalConjecturesUtil

namespace Erdos713.Stability

structure BiDist (G : Type*) [Group G] where
  d : G → G → ℝ
  refl : ∀ g, d g g = 0
  symm : ∀ g h, d g h = d h g
  tri : ∀ g h k, d g k ≤ d g h + d h k
  left : ∀ a g h, d (a*g) (a*h) = d g h
  right : ∀ a g h, d (g*a) (h*a) = d g h

open Finset
open scoped Classical
variable {G : Type*} [Group G] (D : BiDist G)

/-- The points of `A` sent within `t` of `A` by left multiplication by `g`. -/
noncomputable def closeDom (A : Finset G) (t : ℝ) (g : G) :=
  A.filter (fun a => ∃ b ∈ A, D.d (g*a) b ≤ t)

def Good (A : Finset G) (t : ℝ) (g : G) : Prop :=
  (1-t) * (#A : ℝ) ≤ (#(closeDom D A t g) : ℝ)

def Sep (A : Finset G) (s : ℝ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → s ≤ D.d a b

end Erdos713.Stability
