import FormalConjecturesUtil

/-! # Basic toral observables for the log-cut construction -/

namespace LogCut

/-- Representative of the torus coordinate in `[0,1)`. -/
noncomputable def fr (x : ℝ) : ℝ := Int.fract x

/-- Distance of a torus coordinate to zero. -/
noncomputable def normT (x : ℝ) : ℝ := min (fr x) (1 - fr x)

/-- Ordinary half-open phase bucket. -/
noncomputable def bin (m : ℕ) (x : ℝ) : ℤ := ⌊(m : ℝ) * fr x⌋

end LogCut
