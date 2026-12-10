import Submission.E101.Geometry.Basic

/-! Width and ordering information only. The unselected lines can have
arbitrary speeds, and the ambient finite type of rows need not be used. -/
namespace E101

/-- A drawing of the selected rows with four named port intervals, in the
slot order of `D`. -/
structure Ports {W R : Type*} [Fintype W] (D : FourDiagram W R) (A : Finset R) (gap : ℝ) where
  lo : Fin 4 → ℝ
  hi : Fin 4 → ℝ
  bounds : ∀ i, -1 ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ 1
  gaps : ∀ i j, i < j → hi i + gap ≤ lo j
  hits : ∀ r ∈ A, ∀ i, D.vel (D.slot r i) ∈ Set.Icc (lo i) (hi i)

end E101
