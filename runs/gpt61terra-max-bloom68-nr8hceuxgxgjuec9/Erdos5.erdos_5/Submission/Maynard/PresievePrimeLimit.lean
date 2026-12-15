import Submission.Maynard.PrimeFormLimit
import Submission.Maynard.PresieveMassLimit

/-!
# Unconditional pre-sieved Maynard prime-log asymptotic

For a fixed injective tuple and the explicit growing wheel, each actual
pre-sieved prime-log moment has the standard squared-slice limit, provided
the selected pre-sieve class is reduced.  This combines the evaluated
prime form with the unconditional fixed-power Bombieri–Vinogradov
remainder.  The reduced residue may vary with the ambient scale.
-/

open Filter Finset Set MeasureTheory Real Classical
open scoped BigOperators Topology BoundedContinuousFunction

namespace Maynard.PresievePrimeLimit

open Maynard.CoefficientSupport Maynard.SeparatedForms Maynard.SeparatedLocal
open Maynard.Presieve Maynard.SampledRemainders Maynard.PrimeFormLimit
open Maynard.SimplexScale Maynard.PiecewiseTest Maynard.GrowingWheel
open GPY.Bridge GPY.ScaleBounds GPY.LocalUniformInput

/-- Natural prime-log moment scale for the growing wheel. -/
noncomputable def primeScale (δ : ℝ) (k X : ℕ) : ℝ :=
  ((X : ℝ) / ((wheel X).totient : ℝ)) *
    (((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ (k + 1) *
      logScale (level δ X) ^ (k + 1)

theorem primeScale_pos {δ : ℝ} {k X : ℕ} (hX : 0 < X) : 0 < primeScale δ k X := by
  have hW : (0 : ℝ) < wheel X := by exact_mod_cast (wheel_properties X).1
  have hφ : (0 : ℝ) < (wheel X).totient := by
    exact_mod_cast (Nat.totient_pos.mpr (wheel_properties X).1)
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hL : 0 < logScale (level δ X) := by have := logScale_ge_one (level δ X); linarith
  unfold primeScale
  positivity

/-- A fixed logarithmic saving of order `k+2` is sufficient to make the
prime remainder negligible relative to the natural scale. -/
theorem prime_remainder_div_scale_le {δ : ℝ} {k X : ℕ} (hX : 0 < X) :
    ((X : ℝ) / logScale X ^ (k + 2)) / primeScale δ k X ≤ 1 / logScale X := by
  let L := logScale X
  let M := logScale (level δ X)
  let W : ℝ := wheel X
  let φ : ℝ := (wheel X).totient
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hW : 0 < W := by dsimp [W]; exact_mod_cast (wheel_properties X).1
  have hφ : 1 ≤ φ := by
    dsimp [φ]
    exact_mod_cast (Nat.totient_pos.mpr (wheel_properties X).1)
  have hL1 : 1 ≤ L := logScale_ge_one X
  have hM1 : 1 ≤ M := logScale_ge_one (level δ X)
  have hLp : 0 < L := by linarith
  have hφp : 0 < φ := by linarith
  have hMp : 0 < M := by linarith
  have hWL : W ≤ L := (wheel_properties X).2.2
  have hp : W ^ (k + 1) ≤ L ^ (k + 1) := pow_le_pow_left₀ hW.le hWL _
  have hbig : 1 ≤ φ ^ k * M ^ (k + 1) := by
    nlinarith [one_le_pow₀ hφ (n := k), one_le_pow₀ hM1 (n := k + 1)]
  have hnum : 0 ≤ W ^ (k + 1) / L ^ (k + 2) := by positivity
  have heq : ((X : ℝ) / L ^ (k + 2)) /
      (((X : ℝ) / φ) * (φ / W) ^ (k + 1) * M ^ (k + 1)) =
      (W ^ (k + 1) / L ^ (k + 2)) / (φ ^ k * M ^ (k + 1)) := by
    rw [div_pow, pow_succ φ k]
    field_simp
    <;> ring
  change ((X : ℝ) / L ^ (k + 2)) /
      (((X : ℝ) / φ) * (φ / W) ^ (k + 1) * M ^ (k + 1)) ≤ 1 / L
  rw [heq]
  calc
    _ ≤ W ^ (k + 1) / L ^ (k + 2) := div_le_self hnum hbig
    _ ≤ L ^ (k + 1) / L ^ (k + 2) := div_le_div_of_nonneg_right hp (pow_nonneg hLp.le _)
    _ = 1 / L := by
      have hpow : L ^ (k + 2) = L ^ (k + 1) * L := by
        calc
          _ = L ^ ((k + 1) + 1) := by congr 1 <;> omega
          _ = _ := pow_succ _ _
      rw [hpow]
      field_simp

/-- The exact pre-sieved prime local main term has the squared-slice limit
for any eventually reduced moving residue class. -/
theorem tendsto_sampled_prePrimeMain (m H : ℕ) (δ : ℝ) (hδ : δ < 1 / 4)
    (h : Fin (m + 1) → ℕ) (hinj : Function.Injective h) (hbound : ∀ i, h i ≤ H)
    (v : ℕ → ℕ) (i : Fin (m + 1))
    (hred : ∀ᶠ X : ℕ in atTop, Nat.Coprime (v X + h i) (wheel X))
    (F : (Fin (m + 1) → ℝ) →ᵇ ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hsupp : Function.support F ⊆ simplex (m + 1)) :
    Tendsto (fun X : ℕ =>
      prePrimeMain X (wheel X) (v X) (validVectors (m + 1) (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) h i / primeScale δ (m + 1) X)
      atTop (𝓝 (unitSliceJ m F i)) := by
  have hlim := tendsto_sampledPrimeForm m δ hδ i F hF hsupp
  apply hlim.congr'
  filter_upwards [eventually_separates_fixed h hinj hbound, eventually_ge_atTop 1, hred] with X hsep hX hredX
  have hW := (wheel_properties X).1
  have hp : ∀ d ∈ validVectors (m + 1) (level δ X) (wheel X), ∀ j, 0 < d j :=
    fun d hd => (mem_validVectors_iff.mp hd).1
  have hc : ∀ d ∈ validVectors (m + 1) (level δ X) (wheel X),
      Nat.Coprime (wheel X) (∏ j, d j) := fun d hd => (mem_validVectors_iff.mp hd).2.2.2
  rw [prePrimeMain_eq_form hW X (v X) _ _ h i hp hc hsep hredX]
  have hX' : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hφ : (0 : ℝ) < (wheel X).totient := by exact_mod_cast (Nat.totient_pos.mpr hW)
  have ha : (X : ℝ) / ((wheel X).totient : ℝ) ≠ 0 := ne_of_gt (div_pos hX' hφ)
  unfold primeScale
  rw [mul_assoc]
  exact (mul_div_mul_left _ _ ha).symm

/-- The BV prime-log remainder is negligible on the natural growing-wheel
prime scale, uniformly for arbitrary moving residue classes and shifts
whose selected entry is eventually at most the ambient scale. -/
theorem tendsto_sampled_preTheta_error_relative (k : ℕ) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (v : ℕ → ℕ) (h : ℕ → Fin k → ℕ) (i : Fin k)
    (hshift : ∀ᶠ X : ℕ in atTop, h X i ≤ X)
    (F : (Fin k → ℝ) → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) :
    Tendsto (fun X : ℕ =>
      |preThetaMoment X (wheel X) (v X) (validVectors k (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) (h X) i -
       prePrimeMain X (wheel X) (v X) (validVectors k (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) (h X) i| / primeScale δ k X)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun X : ℕ => 4 * (1 / logScale X)) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp tendsto_logScale
    simpa only [one_div, Function.comp_def, mul_zero] using h.const_mul (4 : ℝ)
  have herr := eventually_sampled_preTheta_error_le δ hδ0 hδ k (k + 2) 1 F hF
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop 1] with X hX
    exact div_nonneg (abs_nonneg _) (primeScale_pos (by omega)).le
  · filter_upwards [eventually_ge_atTop 1, herr, hshift] with X hX herrX hshiftX
    have hW := wheel_properties X
    have hsize : (wheel X : ℝ) ≤ logScale X ^ (1 : ℕ) := by simpa using hW.2.2
    have hbound := herrX (wheel X) (v X) (h X) i hW.1 hW.2.1 hsize hshiftX
    have hscale := (primeScale_pos (δ := δ) (k := k) (X := X) (by omega)).le
    have hdiv := div_le_div_of_nonneg_right hbound hscale
    have hrem := prime_remainder_div_scale_le (δ := δ) (k := k) (X := X) (by omega)
    calc
      _ ≤ (4 * (X : ℝ) / logScale X ^ (k + 2)) / primeScale δ k X := hdiv
      _ = 4 * (((X : ℝ) / logScale X ^ (k + 2)) / primeScale δ k X) := by ring
      _ ≤ 4 * (1 / logScale X) := mul_le_mul_of_nonneg_left hrem (by norm_num)

/-- The actual pre-sieved prime-log moment has the squared-slice limit for
any fixed injective tuple and any eventually reduced residue class. -/
theorem tendsto_sampled_preThetaMoment (m H : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (h : Fin (m + 1) → ℕ) (hinj : Function.Injective h) (hbound : ∀ i, h i ≤ H)
    (v : ℕ → ℕ) (i : Fin (m + 1))
    (hred : ∀ᶠ X : ℕ in atTop, Nat.Coprime (v X + h i) (wheel X))
    (F : (Fin (m + 1) → ℝ) →ᵇ ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hsupp : Function.support F ⊆ simplex (m + 1)) :
    Tendsto (fun X : ℕ =>
      preThetaMoment X (wheel X) (v X) (validVectors (m + 1) (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) h i / primeScale δ (m + 1) X)
      atTop (𝓝 (unitSliceJ m F i)) := by
  have hmain := tendsto_sampled_prePrimeMain m H δ hδ h hinj hbound v i hred F hF hsupp
  have hshift : ∀ᶠ X : ℕ in atTop, h i ≤ X :=
    (eventually_ge_atTop H).mono (fun X hX => (hbound i).trans hX)
  have habs := tendsto_sampled_preTheta_error_relative (m + 1) δ hδ0 hδ v (fun _ => h) i hshift F hF
  have hdiff : Tendsto (fun X : ℕ =>
      (preThetaMoment X (wheel X) (v X) (validVectors (m + 1) (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) h i -
       prePrimeMain X (wheel X) (v X) (validVectors (m + 1) (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) h i) / primeScale δ (m + 1) X)
      atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    apply habs.congr'
    filter_upwards [eventually_ge_atTop 1] with X hX
    simp only [Function.comp_def, abs_div,
      abs_of_pos (primeScale_pos (δ := δ) (k := m + 1) (X := X) (by omega))]
  have hlim := hdiff.add hmain
  have hlim' : Tendsto (fun X : ℕ =>
      (preThetaMoment X (wheel X) (v X) (validVectors (m + 1) (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) h i -
       prePrimeMain X (wheel X) (v X) (validVectors (m + 1) (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) h i) / primeScale δ (m + 1) X +
      prePrimeMain X (wheel X) (v X) (validVectors (m + 1) (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) h i / primeScale δ (m + 1) X)
      atTop (𝓝 (unitSliceJ m F i)) := by simpa only [zero_add] using hlim
  apply hlim'.congr'
  filter_upwards [] with X
  ring

#print axioms prime_remainder_div_scale_le
#print axioms tendsto_sampled_prePrimeMain
#print axioms tendsto_sampled_preTheta_error_relative
#print axioms tendsto_sampled_preThetaMoment

end Maynard.PresievePrimeLimit
