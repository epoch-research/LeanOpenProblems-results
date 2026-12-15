import Submission.Maynard.OutsideAverage
import Submission.Maynard.WheelSlack

/-!
# Uniform reduced-wheel average of outside distance factors

The finite CRT/divisor estimate and the power saving in the wheel imply a
uniform bound for a logarithmic window.  The constant depends only on the
dimension, not on the tuple, wheel residue, or window width.
-/

open Filter Finset Real
open scoped BigOperators Topology

namespace Maynard.OutsideAverageLimit

open Maynard.OutsideAverage Maynard.WheelSlack Maynard.GrowingWheel
open GPY.ScaleBounds GPY.SingularCollision GPY.CollisionPowers GPY.DivisorSquareTail

/-- Uniform reduced-wheel average in a window of length at most
`η log X + 1`.  The factor `φ(W)/W` is retained. -/
theorem eventually_sum_gapProduct_sq_le {k : ℕ} (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ (H v : ℕ) (h : Fin k → ℕ),
      (H : ℝ) ≤ η * Real.log (X : ℝ) + 1 →
      (∀ i, h i < H) →
      (∑ s ∈ reducedShifts H (wheel X) v,
        (∏ i, gapWeight 2 (wheelDepth X + 1) (Nat.dist s (h i))) ^ 2) ≤
        (3 * ((k : ℝ) + 1)) *
          (((wheel X).totient : ℝ) / (wheel X : ℝ)) * η * Real.log (X : ℝ) := by
  let A := powerConstant 2 (2 * k)
  let K : ℝ := (k : ℝ) + 1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have htail : Tendsto (fun X : ℕ => squareTail A (wheelDepth X)) atTop (𝓝 0) :=
    (tendsto_squareTail_zero A).comp tendsto_wheelDepth
  have htailsmall := htail.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hboundary := eventually_wheel_interval_boundary_small A (η + 1) (η / 2)
    (by linarith) (by linarith)
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [htailsmall, hboundary, tendsto_wheelDepth.eventually_ge_atTop 1,
    hlog.eventually_ge_atTop (max 1 η⁻¹)] with X ht hb hD hlogX H v h hH hh
  let W := wheel X
  let D := wheelDepth X
  let L := logScale X
  let T := Real.log (X : ℝ)
  let P := logScale H ^ A
  let ρ : ℝ := (W.totient : ℝ) / (W : ℝ)
  let φ : ℝ := W.totient
  have hW : 0 < W := (wheel_properties X).1
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hL : 1 ≤ L := logScale_ge_one X
  have hLp : 0 < L := by linarith
  have hT : 1 ≤ T := (le_max_left 1 η⁻¹).trans hlogX
  have hTi : η⁻¹ ≤ T := (le_max_right 1 η⁻¹).trans hlogX
  have hηT : 1 ≤ η * T := by
    have hh := mul_le_mul_of_nonneg_left hTi hη.le
    simpa only [mul_inv_cancel₀ hη.ne'] using hh
  have hHscale : (H : ℝ) ≤ (η + 1) * L := by
    change (H : ℝ) ≤ η * T + 1 at hH
    have hLeq : L = 1 + T := rfl
    rw [hLeq]
    nlinarith [mul_nonneg hη.le (show 0 ≤ T by linarith)]
  have hHtwo : (H : ℝ) ≤ 2 * η * T := by nlinarith
  have hLtwo : L ≤ 2 * T := by
    change 1 + T ≤ 2 * T
    linarith
  have hP : 1 ≤ P := by
    dsimp [P]
    exact one_le_pow₀ (logScale_ge_one H)
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hφ : 0 ≤ φ := Nat.cast_nonneg _
  have htail' : squareTail A D ≤ 1 := ht.le
  have hWP : (W : ℝ) * P ≤ η * T := by
    have hsmall := hb H hHscale
    change (W : ℝ) * P / L < η / 2 at hsmall
    have hmul := (div_lt_iff₀ hLp).mp hsmall
    have hh := mul_le_mul_of_nonneg_left hLtwo (show 0 ≤ η / 2 by linarith)
    nlinarith
  have hφeq : φ = ρ * (W : ℝ) := by
    dsimp [ρ, φ]
    field_simp
  have hmainfactor : 1 + (k : ℝ) * squareTail A D ≤ K := by
    dsimp [K]
    nlinarith [mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr htail')]
  have hboundfactor : 1 + (k : ℝ) * P ≤ K * P := by
    dsimp [K]
    nlinarith
  have hfinite := sum_gapProduct_sq_le D H v hD h hh
  change (∑ s ∈ reducedShifts H W v,
      (∏ i, gapWeight 2 (D + 1) (Nat.dist s (h i))) ^ 2) ≤
    ρ * (H : ℝ) * (1 + (k : ℝ) * squareTail A D) +
      φ * (1 + (k : ℝ) * P) at hfinite
  have hmain := mul_le_mul_of_nonneg_left hmainfactor (mul_nonneg hρ (Nat.cast_nonneg H))
  have hbound := mul_le_mul_of_nonneg_left hboundfactor hφ
  have hmain' : ρ * (H : ℝ) * K ≤ ρ * (2 * η * T) * K := by
    gcongr
  have hbound' : φ * (K * P) ≤ ρ * K * (η * T) := by
    rw [hφeq]
    have hh := mul_le_mul_of_nonneg_left hWP (mul_nonneg hρ hK)
    nlinarith
  calc
    _ ≤ ρ * (H : ℝ) * (1 + (k : ℝ) * squareTail A D) +
        φ * (1 + (k : ℝ) * P) := hfinite
    _ ≤ ρ * (H : ℝ) * K + φ * (K * P) := add_le_add hmain hbound
    _ ≤ ρ * (2 * η * T) * K + ρ * K * (η * T) := add_le_add hmain' hbound'
    _ = _ := by dsimp [K, ρ, W, T]; ring

#print axioms eventually_sum_gapProduct_sq_le

end Maynard.OutsideAverageLimit
