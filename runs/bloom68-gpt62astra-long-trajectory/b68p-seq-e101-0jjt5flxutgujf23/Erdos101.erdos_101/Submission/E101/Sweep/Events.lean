import Submission.E101.Sweep.Core

/-! Event vertices and their full sets of incident wires. -/

namespace E101.Sweep
open Finset
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X]
/-- The intersection of two dual trajectories (on distinct-slope inputs). -/
def vertex (a b : X → ℝ) (x y : X) : ℝ × ℝ :=
  let t := (b y - b x) / (a x - a y)
  (t, a x * t + b x)

def vertices (a b : X → ℝ) : Finset (ℝ × ℝ) :=
  ((univ : Finset X).offDiag).image fun p => vertex a b p.1 p.2

def hit (a b : X → ℝ) (v : ℝ × ℝ) : Finset X :=
  univ.filter fun x => a x * v.1 + b x = v.2

theorem vertex_mem (a b : X → ℝ) {x y : X} (hxy : x ≠ y) :
    vertex a b x y ∈ vertices a b :=
  mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hxy⟩, rfl⟩

end
end E101.Sweep
