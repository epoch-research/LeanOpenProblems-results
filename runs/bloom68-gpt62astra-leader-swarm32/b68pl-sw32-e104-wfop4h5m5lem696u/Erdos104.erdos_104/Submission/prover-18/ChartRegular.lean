import Submission.ChartProjectionData
import Submission.SectionIrred

/-! # Regular charts of the real plane sections

In both charts the first coordinate is `z²`. A sloping plane retains the conjugate
square as the second coordinate; a vertical plane retains the real lift height.
-/

noncomputable section

namespace Erdos104.ChartProjection

open Polynomial SectionDegree
open scoped ComplexConjugate

private lemma lift_surface (z : ℂ) :
    (z ^ 2 * (conj z) ^ 2 - (height z : ℂ)) ^ 2 = 4 * z ^ 2 * (conj z) ^ 2 := by
  have h : (height z : ℂ) = z ^ 2 * (conj z) ^ 2 - 2 * z * conj z := by
    simp only [height, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_ofNat, ← Complex.mul_conj]
    ring
  rw [h]
  exact lift_relation z (conj z)

private lemma plane_complex {r d : ℝ} {s z : ℂ} (hz : Plane r s d z) :
    (r : ℂ) * (height z : ℂ) + s * z ^ 2 + conj s * (conj z) ^ 2 + d = 0 := by
  have hsum : s * z ^ 2 + conj s * (conj z) ^ 2 = ((2 * (s * z ^ 2).re : ℝ) : ℂ) := by
    calc
      _ = s * z ^ 2 + conj (s * z ^ 2) := by
        rw [map_mul (starRingEnd ℂ) s (z ^ 2), map_pow (starRingEnd ℂ) z 2]
      _ = _ := Complex.add_conj _
  rw [add_assoc ((r : ℂ) * (height z : ℂ)) (s * z ^ 2), hsum]
  change r * height z + 2 * (s * z ^ 2).re + d = 0 at hz
  exact_mod_cast hz

/-- Sloping sections: the chart in `(z², conj(z)²)` is irreducible, with the
nonzero top-degree term in bidegree `(2,2)`. -/
theorem slope_regular {r : ℝ} {s : ℂ} {d : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    Regular r s d := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hu : conj s ≠ 0 := star_ne_zero.mpr hs
  obtain ⟨hn, hcols, htop⟩ := slope_bounds (r : ℂ) s (conj s) d hr' hu
  refine ⟨slope (r : ℂ) s (conj s) d, false, slope_irreducible _ _ _ _ hr' hs hu,
    hn.ge, ⟨by omega, hcols⟩, ⟨2, by decide, htop⟩, ?_⟩
  intro z hz
  change (slope (r : ℂ) s (conj s) d).eval₂ (evalRingHom (z ^ 2)) ((conj z) ^ 2) = 0
  rw [eval₂_evalRingHom]
  exact slope_zero_of_plane (lift_surface z) (plane_complex hz)

/-- Vertical sections avoiding the origin: use `(z², height z)` and the nonzero
pure `x⁴` term of the irreducible chart polynomial. -/
theorem vertical_regular {s : ℂ} {d : ℝ} (hs : s ≠ 0) (hd : d ≠ 0) :
    Regular 0 s d := by
  have hu : conj s ≠ 0 := star_ne_zero.mpr hs
  have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  obtain ⟨hn, hcols, htop⟩ := vertical_bounds s (conj s) (d : ℂ) hs hu
  refine ⟨vertical s (conj s) (d : ℂ), true, vertical_irreducible _ _ _ hu hd',
    hn.ge, ⟨by omega, hcols⟩, ⟨0, by decide, htop⟩, ?_⟩
  intro z hz
  change (vertical s (conj s) (d : ℂ)).eval₂ (evalRingHom (z ^ 2)) (height z : ℂ) = 0
  rw [eval₂_evalRingHom]
  apply vertical_zero_of_plane (lift_surface z)
  simpa only [Complex.ofReal_zero, zero_mul, zero_add] using plane_complex hz

end Erdos104.ChartProjection
