import Submission.HNCat.BasicGeom
import Submission.HNCat.Wheel

/-! # Interface between a C4 wheel and the actual finite palette

The cycle reads `e 0, e 1, e 2, e 3` in order and its spare is `e 4`.
Wheel coordinates are in sixth-turns; local list equations are in radians.
Nothing is required of the tag at a singular angle.
-/

set_option autoImplicit false

namespace HNCat
open Set Filter Topology Wheel Wheel.Letter

structure C4Trace (M : OpenModel) (o : ℂ) (e : Fin 5 ≃ Digit) (R : Rim Letter) : Prop where
  regular {x : ℝ} (hx : x ∈ R.G) : ∀ᶠ t in 𝓝 (x * (Real.pi/3)),
    allowed M (circleMap o 1 t) = allowed M (circleMap o 1 (x * (Real.pi/3)))
  diagA {x : ℝ} (hx : x ∈ R.G) : R.tag x = A ↔
    allowed M (circleMap o 1 (x * (Real.pi/3))) = {e 0, e 2}
  diagB {x : ℝ} (hx : x ∈ R.G) : R.tag x = B ↔
    allowed M (circleMap o 1 (x * (Real.pi/3))) = {e 1, e 3}
  spare {x : ℝ} (hx : x ∈ R.G) : R.tag x = X ↔
    e 4 ∈ allowed M (circleMap o 1 (x * (Real.pi/3)))

end HNCat
