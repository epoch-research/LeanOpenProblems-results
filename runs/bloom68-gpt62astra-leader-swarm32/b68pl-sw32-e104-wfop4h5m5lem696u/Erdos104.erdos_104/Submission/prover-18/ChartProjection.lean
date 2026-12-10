import Submission.ChartRegular

/-! # A uniform projection for each ordinary real lift-plane

The constant-height and through-origin vertical planes give actual bilinear
supports for the *original* sites. Every other plane has one irreducible
quartic in squared abscissa and the chosen ordinate, usable at both snapshots.
-/

namespace Erdos104.ChartProjection
open Polynomial
open scoped ComplexConjugate

private def radiusForm (t : ℂ) : Fin 4 → ℂ := ![-t, 0, 0, 1]
private def axisForm (t : ℂ) : Fin 4 → ℂ := ![0, 1, -t, 0]

private lemma radius_ne (t : ℂ) : radiusForm t ≠ 0 := by
  intro h; simpa [radiusForm] using congrFun h 3

private lemma axis_ne (t : ℂ) : axisForm t ≠ 0 := by
  intro h; simpa [axisForm] using congrFun h 1

private lemma radius_on {z t : ℂ} (h : z*star z=t) : form (radiusForm t) z=0 := by
  change z*conj z=t at h
  simp [form, radiusForm, h]

private lemma axis_on {z t : ℂ} (h : z=t*star z) : form (axisForm t) z=0 := by
  change z=t*conj z at h
  simp [form, axisForm, h.symm]

/-- Cutting the height coordinate at a constant gives at most two values of
`z bar(z)`, even if its quadratic has a repeated root or no real root. -/
theorem horizontal {r d : ℝ} (hr : r≠0) : Covered r 0 d := by
  have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (1 - (d:ℂ)/(r:ℂ)) zero_lt_two
  refine ⟨radiusForm (1+v), radiusForm (1-v), radius_ne _, radius_ne _, ?_⟩
  intro z hz
  have h : r*((Complex.normSq z)^2-2*Complex.normSq z)+d=0 := by simpa [Plane,height] using hz
  have hu : (r:ℂ)*((z*star z)^2-2*(z*star z))+(d:ℂ)=0 := by
    change (r:ℂ)*((z*conj z)^2-2*(z*conj z))+(d:ℂ)=0
    rw [Complex.mul_conj]; exact_mod_cast h
  have hs : (z*star z-1)^2=v^2 := by
    rw [hv]; field_simp [hr']; linear_combination hu
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h₁ | h₂
  · exact Or.inl (radius_on (by linear_combination h₁))
  · exact Or.inr (radius_on (by linear_combination h₂))

/-- A vertical plane through the origin factors as two affine-linear forms on
the original complex coordinates; no arbitrary rotation of the snapshots is needed. -/
theorem vertical_origin {s : ℂ} (hs : s≠0) : Covered 0 s 0 := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (-(conj s) / s) zero_lt_two
  refine ⟨axisForm v, axisForm (-v), axis_ne _, axis_ne _, ?_⟩
  intro z hz
  have h : 2*(s*z^2).re=0 := by simpa [Plane] using hz
  have hu : s*z^2+conj s*(conj z)^2=0 := by
    calc s*z^2+conj s*(conj z)^2 = s*z^2+conj (s*z^2) := by rw [map_mul (starRingEnd ℂ),map_pow (starRingEnd ℂ)]
         _ = ((2*(s*z^2).re:ℝ):ℂ) := Complex.add_conj _
         _ = 0 := by rw [h,Complex.ofReal_zero]
  have heq : z^2=(v*star z)^2 := by
    rw [mul_pow,hv]; change z^2=(-(conj s)/s)*(conj z)^2
    field_simp [hs]; linear_combination hu
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h₁ | h₂
  · exact Or.inl (axis_on h₁)
  · exact Or.inr (axis_on (by rwa [neg_mul]))

/-- Complete classification, with a single choice usable on all sites in both
snapshots. Each branch refers to the given `(r,s,d)` itself. -/
theorem classify (r : ℝ) (s : ℂ) (d : ℝ) (hn : r≠0 ∨ s≠0) : Covered r s d ∨ Regular r s d := by
  by_cases hs : s=0
  · subst s; exact Or.inl (horizontal (hn.resolve_right (by simp)))
  by_cases hr : r=0
  · subst r
    by_cases hd : d=0
    · subst d; exact Or.inl (vertical_origin hs)
    · exact Or.inr (vertical_regular hs hd)
  · exact Or.inr (slope_regular hr hs)

end Erdos104.ChartProjection
