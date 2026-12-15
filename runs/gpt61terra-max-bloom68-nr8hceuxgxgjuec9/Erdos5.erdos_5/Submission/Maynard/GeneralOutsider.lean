import Submission.Maynard.OutsideMainBound
import Submission.Maynard.GeneralWeightedSupply

/-!
# Uniform outside-prime errors for an arbitrary detector

The summed outside-prime Bombieri--Vinogradov error and the elementary
weighted comparison are stated here for any dimension and bounded profile.
Together with the existing dimension-uniform local-main-term bound, this
allows the finite weighted deletion argument to use any verified Maynard
witness, rather than only the first 10,000-dimensional one.
-/

open Filter Finset Set Real
open scoped BigOperators Topology

namespace Maynard.GeneralOutsider

open Maynard.MultiSieve Maynard.CoefficientSupport Maynard.Presieve
open Maynard.PresieveMassLimit Maynard.GrowingWheel Maynard.SampledRemainders
open Maynard.WeightedSupply Maynard.WeightedRemoval Maynard.WeightedPintz
open Maynard.OutsiderBV Maynard.OutsiderReduction GPY.Bridge GPY.ScaleBounds

/-- Sampled total outside-prime logarithmic moment, with arbitrary test. -/
noncomputable def sampledOutsideTheta {k : ℕ} (δ : ℝ) (F : (Fin k → ℝ) → ℝ)
    (X v : ℕ) (h : Fin k → ℕ) : ℝ :=
  ∑ s ∈ outsideShifts h,
    outsiderTheta X (wheel X) v (validVectors k (level δ X) (wheel X))
      (sampledCoefficient (level δ X) (wheel X) F) h s

/-- Corresponding sum of exact finite local main terms. -/
noncomputable def sampledOutsideMain {k : ℕ} (δ : ℝ) (F : (Fin k → ℝ) → ℝ)
    (X v : ℕ) (h : Fin k → ℕ) : ℝ :=
  ∑ s ∈ outsideShifts h,
    outsiderMain X (wheel X) v (validVectors k (level δ X) (wheel X))
      (sampledCoefficient (level δ X) (wheel X) F) h s

/-- Total weight of outside-prime events for the same sampled profile. -/
noncomputable def sampledOutsideWeight {k : ℕ} (δ : ℝ) (F : (Fin k → ℝ) → ℝ)
    (X v : ℕ) (h : Fin k → ℕ) : ℝ :=
  outsideWeight (activeBases X v) (tupleWidth h)
    (validVectors k (level δ X) (wheel X))
    (sampledCoefficient (level δ X) (wheel X) F) h

theorem sampledOutsideWeight_mul_log_le_theta {k X v : ℕ} (δ : ℝ)
    (F : (Fin k → ℝ) → ℝ) (h : Fin k → ℕ) (hX : 2 ≤ X) :
    Real.log (X : ℝ) * sampledOutsideWeight δ F X v h ≤
      sampledOutsideTheta δ F X v h := by
  exact outsideWeight_mul_log_le_theta _ _ h (tupleWidth h) hX

/-- The summed outside BV error is negligible compared with the actual
mass scale, uniformly for any logarithmically short moving tuple. -/
theorem eventually_sampled_outside_error_small {k : ℕ} (δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (F : (Fin k → ℝ) → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (h : ℕ → Fin k → ℕ) (v : ℕ → ℕ) (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε)
    (hwidth : ∀ᶠ X : ℕ in atTop,
      ((tupleWidth (h X) + 1 : ℕ) : ℝ) ≤ C * logScale X)
    (hshift : ∀ᶠ X : ℕ in atTop, tupleWidth (h X) ≤ X) :
    ∀ᶠ X : ℕ in atTop,
      |sampledOutsideTheta δ F X (v X) (h X) -
        sampledOutsideMain δ F X (v X) (h X)| <
          ε * massScale δ k X * Real.log (X : ℝ) := by
  have hbv := eventually_sum_sampled_outsiderTheta_error_le δ hδ0 hδ k (k + 3) 1 F hF
  have hsmall : Tendsto (fun X : ℕ => (4 * C) / logScale X) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp Maynard.GrowingWheel.tendsto_logScale).const_mul (4 * C)
    simpa only [one_div, div_eq_mul_inv, Function.comp_def, mul_zero] using h
  have hsmall' := hsmall.eventually (Iio_mem_nhds hε)
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hbv, hwidth, hshift, hsmall', hlog.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with X hBV hwidthX hshiftX hs hlogX hX
  let L : ℝ := logScale X
  let S : ℝ := massScale δ k X
  let B := outsideShifts (h X)
  have hL : 1 ≤ L := logScale_ge_one X
  have hLp : 0 < L := by linarith
  have hS : 0 < S := massScale_pos (by omega)
  have hB : (B.card : ℝ) ≤ C * L := by
    have hc : (B.card : ℝ) ≤ ((tupleWidth (h X) + 1 : ℕ) : ℝ) := by
      exact_mod_cast outsideShifts_card_le (h X)
    exact hc.trans hwidthX
  have hBshift : ∀ s ∈ B, s ≤ X := by
    intro s hsB
    have hsrange := (Finset.mem_sdiff.mp hsB).1
    have hswidth : s ≤ tupleWidth (h X) := by
      have := Finset.mem_range.mp hsrange
      omega
    exact hswidth.trans hshiftX
  have hW := wheel_properties X
  have hWsize : (wheel X : ℝ) ≤ logScale X ^ (1 : ℕ) := by simpa using hW.2.2
  have he := hBV (wheel X) (v X) (h X) B hW.1 hW.2.1 hWsize hBshift
  change |sampledOutsideTheta δ F X (v X) (h X) - sampledOutsideMain δ F X (v X) (h X)| ≤
    (B.card : ℝ) * (4 * (X : ℝ) / L ^ (k + 3)) at he
  have hfactor : 0 ≤ 4 * (X : ℝ) / L ^ (k + 3) := by positivity
  have hbound := mul_le_mul_of_nonneg_right hB hfactor
  have heq : (C * L) * (4 * (X : ℝ) / L ^ (k + 3)) =
      (4 * C) * ((X : ℝ) / L ^ (k + 2)) := by
    have hp : L ^ (k + 3) = L ^ (k + 2) * L := by
      rw [show k + 3 = (k + 2) + 1 by omega, pow_succ]
    rw [hp]
    field_simp
  have hrem := mass_remainder_div_scale_le (δ := δ) (k := k) (X := X) (by omega)
  change (((X : ℝ) / L ^ (k + 2)) / S) ≤ 1 / L at hrem
  have hrem' : (X : ℝ) / L ^ (k + 2) ≤ S / L := by
    have hh := (div_le_iff₀ hS).mp hrem
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hh
  have herr : |sampledOutsideTheta δ F X (v X) (h X) -
      sampledOutsideMain δ F X (v X) (h X)| ≤ (4 * C) * (S / L) := by
    calc
      _ ≤ (B.card : ℝ) * (4 * (X : ℝ) / L ^ (k + 3)) := he
      _ ≤ (C * L) * (4 * (X : ℝ) / L ^ (k + 3)) := hbound
      _ = (4 * C) * ((X : ℝ) / L ^ (k + 2)) := heq
      _ ≤ (4 * C) * (S / L) := mul_le_mul_of_nonneg_left hrem' (mul_nonneg (by norm_num) hC)
  have hs' : (4 * C) / L < ε := hs
  have hprod := mul_lt_mul_of_pos_right hs' hS
  have hlogmul : ε * S ≤ ε * S * Real.log (X : ℝ) := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hlogX (mul_nonneg hε.le hS.le)
  calc
    _ ≤ (4 * C) * (S / L) := herr
    _ = ((4 * C) / L) * S := by ring
    _ < ε * S := hprod
    _ ≤ ε * S * Real.log (X : ℝ) := hlogmul

#print axioms sampledOutsideWeight_mul_log_le_theta
#print axioms eventually_sampled_outside_error_small

end Maynard.GeneralOutsider
