import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Regular finite dense-open colour charts in the complex plane, with forbidden distance one. -/
namespace HN4
open Set Filter
open scoped Topology
abbrev Plane := ℂ
abbrev Label := Fin 5
structure Chart where
  U : Label → Set Plane
  opened : ∀ i, IsOpen (U i)
  regular : ∀ i, interior (closure (U i)) = U i
  disj : ∀ i j, i ≠ j → Disjoint (U i) (U j)
  dense : Dense (⋃ i, U i)
  proper : ∀ {i x y}, x ∈ U i → y ∈ U i → dist x y ≠ 1

namespace Chart
variable (C : Chart)
abbrev F (i : Label) : Set Plane := closure (C.U i)
noncomputable def L (x : Plane) : Finset Label := by classical exact Finset.univ.filter fun i => x ∈ C.F i
@[simp] theorem mem_L {i : Label} {x : Plane} : i ∈ C.L x ↔ x ∈ C.F i := by classical simp [L]
end Chart
end HN4
