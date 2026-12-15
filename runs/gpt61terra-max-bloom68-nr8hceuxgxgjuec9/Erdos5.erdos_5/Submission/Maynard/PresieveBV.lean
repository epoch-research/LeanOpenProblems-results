import Submission.Maynard.Presieve

/-!
# Unconditional BV remainders with a growing pre-sieve

The extra-coordinate encoding allows the existing axiom-clean
multidimensional BV and mass remainders to cover every squarefree pre-sieve
modulus `W` of at most a fixed power of `1+log X`.  Divisor-vector products
are required to be squarefree and coprime to `W`, as in the standard
Maynard setup.  There is ample power-level slack: the extra factor `W` is
absorbed by changing `δ` to `δ/2`.

These are uniform error estimates, not local-main-term evaluations.
-/

open Filter Finset Real
open scoped Topology BigOperators

namespace Maynard.PresieveBV

open Maynard.MultiSieve Maynard.MultiProgressions Maynard.MultiBV Maynard.MultiMass
open Maynard.Presieve GPY.Bridge GPY.ScaleBounds

/-- Any fixed logarithmic power is negligible compared to any positive
real power of the scale. -/
theorem tendsto_logScale_pow_div_rpow (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun X : ℕ => logScale X ^ m / (X : ℝ) ^ ε) atTop (𝓝 0) := by
  have hsmall : Tendsto (fun X : ℕ => Real.log (X : ℝ) ^ m / (X : ℝ) ^ ε)
      atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (m : ℝ) hε).tendsto_div_nhds_zero
    simpa only [Function.comp_def, Real.rpow_natCast] using
      h.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun X : ℕ => (2 : ℝ) ^ m *
      (Real.log (X : ℝ) ^ m / (X : ℝ) ^ ε)) atTop (𝓝 0) := by
    simpa using hsmall.const_mul ((2 : ℝ) ^ m)
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [] with X
    exact div_nonneg (pow_nonneg (le_trans (by norm_num) (logScale_ge_one X)) _)
      (Real.rpow_nonneg (Nat.cast_nonneg X) ε)
  · have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hlog.eventually_ge_atTop 1] with X hX
    have hb : logScale X ≤ 2 * Real.log (X : ℝ) := by dsimp [logScale]; linarith
    have hp := pow_le_pow_left₀ (le_trans (by norm_num) (logScale_ge_one X)) hb m
    have hd := div_le_div_of_nonneg_right hp (Real.rpow_nonneg (Nat.cast_nonneg X) ε)
    simpa only [mul_pow, mul_div_assoc] using hd

/-- A polylogarithmic pre-sieving modulus fits into the spare power level.
The bound is uniform in all such `W`. -/
theorem eventually_presieve_level (δ : ℝ) (hδ : 0 < δ) (hδq : δ < 1 / 4)
    (w : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ W : ℕ,
      (W : ℝ) ≤ logScale X ^ w → W * level δ X ≤ level (δ / 2) X := by
  have heps : 0 < δ / 2 := by linarith
  have hsmall := (tendsto_logScale_pow_div_rpow w heps).eventually
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [eventually_ge_atTop 1, hsmall] with X hX hsmallX
  intro W hW
  have hXp : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hpow : 0 < (X : ℝ) ^ (δ / 2) := Real.rpow_pos_of_pos hXp _
  have hL : logScale X ^ w ≤ (X : ℝ) ^ (δ / 2) :=
    le_of_lt ((div_lt_one hpow).mp hsmallX)
  have hR : (level δ X : ℝ) ≤ (X : ℝ) ^ ((1 / 4 : ℝ) - δ) := by
    exact Nat.floor_le (Real.rpow_nonneg hXp.le _)
  have hpow0 : 0 ≤ (X : ℝ) ^ ((1 / 4 : ℝ) - δ) := Real.rpow_nonneg hXp.le _
  have hL0 : 0 ≤ logScale X ^ w := pow_nonneg (by have := logScale_ge_one X; linarith) _
  have hproduct : ((W * level δ X : ℕ) : ℝ) ≤ (X : ℝ) ^ ((1 / 4 : ℝ) - δ / 2) := by
    calc
      _ = (W : ℝ) * (level δ X : ℝ) := by push_cast; rfl
      _ ≤ logScale X ^ w * (X : ℝ) ^ ((1 / 4 : ℝ) - δ) :=
        mul_le_mul hW hR (Nat.cast_nonneg _) hL0
      _ ≤ (X : ℝ) ^ (δ / 2) * (X : ℝ) ^ ((1 / 4 : ℝ) - δ) :=
        mul_le_mul_of_nonneg_right hL hpow0
      _ = _ := by
        rw [← Real.rpow_add hXp]
        congr 1
        ring
  change W * level δ X ≤ ⌊(X : ℝ) ^ ((1 / 4 : ℝ) - δ / 2)⌋₊
  exact Nat.le_floor hproduct

/-- Uniform, unconditional prime-log error in a pre-sieved residue class,
for every fixed logarithmic saving. -/
theorem eventually_preTheta_error_le (δ : ℝ) (hδ : 0 < δ) (hδq : δ < 1 / 4)
    (k b t w : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ (W v : ℕ) (D : Finset (Fin k → ℕ))
      (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (i : Fin k),
      0 < W → Squarefree W → (W : ℝ) ≤ logScale X ^ w →
      (∀ d ∈ D, ∀ j, 0 < d j) →
      (∀ d ∈ D, (∏ j, d j) ≤ level δ X) →
      (∀ d ∈ D, Squarefree (∏ j, d j)) →
      (∀ d ∈ D, Nat.Coprime W (∏ j, d j)) →
      (∀ d ∈ D, |coeff d| ≤ logScale X ^ b) → h i ≤ X →
      |preThetaMoment X W v D coeff h i - prePrimeMain X W v D coeff h i| ≤
        4 * (X : ℝ) / logScale X ^ t := by
  have hδ2 : 0 < δ / 2 := by linarith
  have hδ2q : δ / 2 < 1 / 4 := by linarith
  have hE := eventually_thetaMoment_error_le (δ / 2) hδ2 hδ2q (k + 1) b t
  have hlevel := eventually_presieve_level δ hδ hδq w
  filter_upwards [hE, hlevel] with X hE hlevel
  intro W v D coeff h i hW hWsf hWsize hpos hR hsq hcop hcoeff hi
  obtain ⟨hp, hr, hc⟩ := extended_support_properties hW D coeff (logScale X ^ b)
    hpos hR hcoeff
  have hr' : ∀ d ∈ extendSupport W D, (∏ j, d j) ≤ level (δ / 2) X := by
    intro d hd
    exact (hr d hd).trans (hlevel W hWsize)
  have hs := extended_support_squarefree hWsf D hsq hcop
  have hi' : extendShifts W v h i.succ ≤ X := by simpa [extendShifts] using hi
  have he := hE (extendSupport W D) (extendCoeff coeff) (extendShifts W v h) i.succ
    hp hr' hs hc hi'
  rw [preThetaMoment_eq_extended hW, prePrimeMain]
  exact he

/-- The corresponding unconditional mass remainder.  No squarefreeness or
coprimality assumption is needed for this unweighted estimate. -/
theorem eventually_preMass_error_le (δ : ℝ) (hδ : 0 < δ) (hδq : δ < 1 / 4)
    (k b t w : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ (W v : ℕ) (D : Finset (Fin k → ℕ))
      (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ),
      0 < W → (W : ℝ) ≤ logScale X ^ w →
      (∀ d ∈ D, ∀ j, 0 < d j) →
      (∀ d ∈ D, (∏ j, d j) ≤ level δ X) →
      (∀ d ∈ D, |coeff d| ≤ logScale X ^ b) →
      |preMass X W v D coeff h - preMassMain X W v D coeff h| ≤
        (X : ℝ) / logScale X ^ t := by
  have hδ2 : 0 ≤ δ / 2 := by linarith
  have hE := eventually_mass_error_le (δ / 2) hδ2 (k + 1) b t
  have hlevel := eventually_presieve_level δ hδ hδq w
  filter_upwards [hE, hlevel] with X hE hlevel
  intro W v D coeff h hW hWsize hpos hR hcoeff
  obtain ⟨hp, hr, hc⟩ := extended_support_properties hW D coeff (logScale X ^ b)
    hpos hR hcoeff
  have hr' : ∀ d ∈ extendSupport W D, (∏ j, d j) ≤ level (δ / 2) X := by
    intro d hd
    exact (hr d hd).trans (hlevel W hWsize)
  have he := hE (extendSupport W D) (extendCoeff coeff) (extendShifts W v h) hp hr' hc
  rw [preMass_eq_extended hW, preMassMain]
  exact he

#print axioms tendsto_logScale_pow_div_rpow
#print axioms eventually_presieve_level
#print axioms eventually_preTheta_error_le
#print axioms eventually_preMass_error_le

end Maynard.PresieveBV
