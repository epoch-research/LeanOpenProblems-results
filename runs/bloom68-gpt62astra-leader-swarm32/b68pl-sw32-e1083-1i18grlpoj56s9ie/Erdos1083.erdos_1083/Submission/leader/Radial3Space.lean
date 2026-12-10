import Submission.RadialPhysicalScope
import Submission.RadialMetricInputs
import Submission.PhysicalPlaneCaps
import Submission.RadialStationary

/-! # Three-dimensional regular-pin estimates on the actual metric configurations

All counts refer to one and the same retained physical configuration. Over the
complex numbers one uses spatial prime-curve components; the final pin and
row estimates use the original real coordinates, also in a gnomonic chart.
The numerical parameters are functions of the *original* number `n` of points.
-/

namespace Erdos1083.Radial3Space

open Filter Finset RadialScope SphericalCoordinates RadialIdeals

private theorem palette_le {s n : ℕ} (hs : (s : ℝ) ≤ (n : ℝ) ^ (2/3 : ℝ)) : s ≤ (radius n)^2 := by
  have h := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Nat.le_ceil ((n:ℝ)^(1/3:ℝ))) 2
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), show (1/3:ℝ)*(2:ℕ) = 2/3 by norm_num] at h
  exact_mod_cast hs.trans h

private theorem complex_sites_injOn {X : Type*} (Q : Finset X) {z : X → Fin 3 → ℝ} (hz : Set.InjOn z Q) :
    Set.InjOn (fun p i => algebraMap ℝ ℂ (z p i)) Q := by
  intro x hx y hy he
  exact hz hx hy (funext fun i => (algebraMap ℝ ℂ).injective (congrFun he i))

private theorem site_map {d : ℕ} (R : Frame d) :
    (fun p i => algebraMap ℝ ℂ (site R p i)) = fun p => MetricCurveMass.siteK ℂ (R p) := by
  funext p i
  change algebraMap ℝ ℂ ((R p 0)⁻¹ * R p i.succ) = algebraMap ℝ ℂ (R p i.succ / R p 0)
  rw [div_eq_mul_inv, mul_comm]

/-- On every sufficiently large scale a physical cloud with palette at most
`n ^ (2/3)` yields a common set of good pins and total interpolation cost at
most `n ^ (2/3+ξ)`. The plane cap is the genuine lower-dimensional one. -/
theorem euclidean (h₂ : DimensionCap.Euclidean 2) {ξ : ℝ} (hξ : 0 < ξ) (A T : ℕ) (hA : 1 ≤ A) :
    ∀ᶠ n : ℕ in atTop, ∀ Q : Finset (E 3), Q.card ≤ n → n ≤ A*Q.card →
      (distinctDistances Q : ℝ) ≤ (n : ℝ) ^ (2/3 : ℝ) →
      (∃ G, Typical Q (fun p => p.ofLp) G (budget ξ n)) ∧
      T*(budget ξ n+1)+T ≤ ⌊(n:ℝ)^(2/3+ξ)⌋₊ := by
  classical
  have ht : 0 < loss ξ := lt_min (by positivity) (by norm_num)
  obtain ⟨c, _, hc⟩ := PhysicalPlaneCaps.euclidean h₂ ht
  filter_upwards [eventually_typical (X := E 3) (ι := Curve ℂ) (K := ℂ) hξ A 8 T hA (by decide),
    eventually_plane hξ c, eventually_numbers hξ A 8 T] with n htyp hplane hn
  intro Q hQ hN hpalette
  let z : E 3 → Fin 3 → ℝ := fun p => p.ofLp
  let z' := fun p i => algebraMap ℝ ℂ (z p i)
  have hz : Set.InjOn z Q := (WithLp.ofLp_injective 2).injOn
  have hL : PhysicalPlaneCaps.Cap Q z ⌊c * ((distinctDistances Q:ℝ)+1) ^ (1+loss ξ)⌋₊ := by
    simpa only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self] using hc Q
  have hL' := hL.over ℂ
  have hle := Nat.floor_le_of_le (hplane (distinctDistances Q) hpalette)
  obtain ⟨⟨G,hG⟩, hdeg⟩ := htyp Q z' (complex_sites_injOn Q hz) hQ hN
    (RadialMetricInputs.curveData_euclidean (K:=ℂ) Q hn.2.1 (by decide) (palette_le hpalette) (RadialStationary.stationary_bound 8 le_rfl))
    (fun p _ v hv => (hL'.centered (z' p) v hv).trans hle)
  exact ⟨⟨G, hG.restrict_field (algebraMap ℝ ℂ)⟩, hdeg⟩

/-- The same estimate for any nonsingular injective gnomonic site chart on a
unit-spherical cloud, with distances measured before the change of coordinates. -/
theorem spherical (h₂ : DimensionCap.Spherical 2) {ξ : ℝ} (hξ : 0 < ξ) (A T : ℕ) (hA : 1 ≤ A) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Finset (E 4)) (R : Frame 3), (∀ p∈Q, ‖p‖=1) →
      (∀ p∈Q, (R p) 0 ≠ 0) → Set.InjOn (site R) Q → Q.card ≤ n → n ≤ A*Q.card →
      (distinctDistances Q : ℝ) ≤ (n : ℝ) ^ (2/3 : ℝ) →
      (∃ G, Typical Q (site R) G (budget ξ n)) ∧
      T*(budget ξ n+1)+T ≤ ⌊(n:ℝ)^(2/3+ξ)⌋₊ := by
  classical
  have ht : 0 < loss ξ := lt_min (by positivity) (by norm_num)
  obtain ⟨c, _, hc⟩ := PhysicalPlaneCaps.spherical h₂ ht
  filter_upwards [eventually_typical (X := E 4) (ι := Curve ℂ) (K := ℂ) hξ A 8 T hA (by decide),
    eventually_plane hξ c, eventually_numbers hξ A 8 T] with n htyp hplane hn
  intro Q R hunit hchart hinj hQ hN hpalette
  let z' := fun p i => algebraMap ℝ ℂ (site R p i)
  have hL : PhysicalPlaneCaps.Cap Q (site R) ⌊c * ((distinctDistances Q:ℝ)+1) ^ (1+loss ξ)⌋₊ := by
    simpa only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_self] using hc R Q hunit hchart
  have hL' := hL.over ℂ
  have H := RadialMetricInputs.curveData_gnomonic (K:=ℂ) Q R hunit hchart
    hn.2.1 (C:=8) (by decide) (palette_le hpalette) (RadialStationary.stationary_bound 8 le_rfl)
  rw [← site_map R] at H
  have hle := Nat.floor_le_of_le (hplane (distinctDistances Q) hpalette)
  obtain ⟨⟨G,hG⟩, hdeg⟩ := htyp Q z' (complex_sites_injOn Q hinj) hQ hN H
    (fun p _ v hv => (hL'.centered (z' p) v hv).trans hle)
  exact ⟨⟨G, hG.restrict_field (algebraMap ℝ ℂ)⟩, hdeg⟩

end Erdos1083.Radial3Space
