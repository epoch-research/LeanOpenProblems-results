import Mathlib.Algebra.Algebra.Field
import Mathlib.Algebra.Group.Even
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Three rational points on a split unit circle

On `(z - u) * (w - v) = 1`, the chord quotient `(zᵢ - zⱼ) / (wⱼ - wᵢ)` equals
`(zᵢ - u) * (zⱼ - u)` when `zᵢ ≠ zⱼ`. Subtracting the quotients for chords 12 and 13
gives `(z₁ - u) * (z₂ - z₃)`, so `z₁ - u` lies in the field of the three points.
-/

namespace Erdos104.ProperLens

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

local notation "ι" => algebraMap F L

private lemma chord_product {z w z' w' u v : L}
    (h : (z - u) * (w - v) = 1) (h' : (z' - u) * (w' - v) = 1) :
    (z - u) * (z' - u) * (w' - w) = z - z' := by
  linear_combination (z - u) * h' - (z' - u) * h

private lemma map_chord_quotient {z w z' w' : F} {u v : L} (hz : z ≠ z')
    (h : (ι z - u) * (ι w - v) = 1) (h' : (ι z' - u) * (ι w' - v) = 1) :
    ι ((z - z') / (w' - w)) = (ι z - u) * (ι z' - u) := by
  have hc := chord_product h h'
  have hw : ι w' - ι w ≠ 0 :=
    right_ne_zero_of_mul (hc.trans_ne (sub_ne_zero.mpr ((algebraMap F L).injective.ne hz)))
  rw [map_div₀, map_sub, map_sub, div_eq_iff hw]
  exact hc.symm

/-- If three `F`-points with distinct first coordinates lie on a common split unit circle
with center in `L`, the lens discriminant of the first two points is a square **in `F`**.
This holds in arbitrary characteristic. -/
theorem threePoint_square (z1 w1 z2 w2 z3 w3 : F) (u v : L)
    (h12 : z1 ≠ z2) (h13 : z1 ≠ z3) (h23 : z2 ≠ z3)
    (h1 : (ι z1 - u) * (ι w1 - v) = 1) (h2 : (ι z2 - u) * (ι w2 - v) = 1)
    (h3 : (ι z3 - u) * (ι w3 - v) = 1) :
    let D := (z1 - z2) * (w1 - w2)
    IsSquare (D * (D - 4)) := by
  -- The two chord products from the first point have common factor `ι z1 - u`.
  let t := ((z1 - z2) / (w2 - w1) - (z1 - z3) / (w3 - w1)) / (z2 - z3)
  have ht : ι t = ι z1 - u := by
    dsimp only [t]
    rw [map_div₀, map_sub, map_sub, map_chord_quotient h12 h1 h2, map_chord_quotient h13 h1 h3,
      div_eq_iff (sub_ne_zero.mpr ((algebraMap F L).injective.ne h23)), ← mul_sub,
      sub_sub_sub_cancel_right]
  -- The root is `(w1 - w2) * ((z1 - u) + (z2 - u))`, expressed over `F`.
  refine ⟨(w1 - w2) * (2 * t - (z1 - z2)), (algebraMap F L).injective ?_⟩
  simp only [map_mul, map_sub, map_ofNat, ht]
  linear_combination 4 * (ι w1 - ι w2) * chord_product h1 h2

end Erdos104.ProperLens
