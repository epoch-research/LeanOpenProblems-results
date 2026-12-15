import Submission.Maynard.MassFormLimit
import Submission.Maynard.SampledRemainders

/-!
# Unconditional pre-sieved Maynard mass asymptotic

For a fixed injective tuple and the explicit growing wheel, the actual
pre-sieved square-weight mass has the expected unit-simplex mass limit.  The
local main term is evaluated by the verified multidimensional mass form;
the elementary pre-sieve remainder is negligible on the same scale.  The
residue class may vary arbitrarily.  This result does not evaluate the prime
moment and does not prove bounded prime gaps.
-/

open Filter Finset Set MeasureTheory Real Classical
open scoped BigOperators Topology BoundedContinuousFunction

namespace Maynard.PresieveMassLimit

open Maynard.CoefficientSupport Maynard.SeparatedForms Maynard.SeparatedLocal
open Maynard.Presieve Maynard.SampledRemainders Maynard.MassFormLimit
open Maynard.SimplexScale Maynard.PiecewiseTest Maynard.GrowingWheel
open GPY.Bridge GPY.ScaleBounds GPY.LocalUniformInput

/-- Natural mass scale for the explicit wheel and fixed-power level. -/
noncomputable def massScale (δ : ℝ) (k X : ℕ) : ℝ :=
  ((X : ℝ) / (wheel X : ℝ)) *
    (((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ k * logScale (level δ X) ^ k

theorem massScale_pos {δ : ℝ} {k X : ℕ} (hX : 0 < X) : 0 < massScale δ k X := by
  have hW : (0 : ℝ) < wheel X := by exact_mod_cast (wheel_properties X).1
  have hφ : (0 : ℝ) < (wheel X).totient := by
    exact_mod_cast (Nat.totient_pos.mpr (wheel_properties X).1)
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hL : 0 < logScale (level δ X) := by have := logScale_ge_one (level δ X); linarith
  unfold massScale
  positivity

/-- A simple uniform majorant: an `X/logScale(X)^(k+2)` remainder divided
by the natural mass scale is at most `1/logScale(X)`. -/
theorem mass_remainder_div_scale_le {δ : ℝ} {k X : ℕ} (hX : 0 < X) :
    ((X : ℝ) / logScale X ^ (k + 2)) / massScale δ k X ≤ 1 / logScale X := by
  let L := logScale X
  let M := logScale (level δ X)
  let W : ℝ := wheel X
  let φ : ℝ := (wheel X).totient
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hW : 0 < W := by dsimp [W]; exact_mod_cast (wheel_properties X).1
  have hW1 : 1 ≤ W := by dsimp [W]; exact_mod_cast (wheel_properties X).1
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
  have hbig : 1 ≤ φ ^ k * M ^ k := by
    nlinarith [one_le_pow₀ hφ (n := k), one_le_pow₀ hM1 (n := k)]
  have hnum : 0 ≤ W ^ (k + 1) / L ^ (k + 2) := by positivity
  have heq : ((X : ℝ) / L ^ (k + 2)) /
      (((X : ℝ) / W) * (φ / W) ^ k * M ^ k) =
      (W ^ (k + 1) / L ^ (k + 2)) / (φ ^ k * M ^ k) := by
    rw [div_pow, pow_succ W k]
    field_simp
    <;> ring
  change ((X : ℝ) / L ^ (k + 2)) /
      (((X : ℝ) / W) * (φ / W) ^ k * M ^ k) ≤ 1 / L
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

/-- The exact pre-sieved local mass main term has the unit-simplex mass
limit for any choice of residue classes. -/
theorem tendsto_sampled_preMassMain (k H : ℕ) (δ : ℝ) (hδ : δ < 1 / 4)
    (h : Fin k → ℕ) (hinj : Function.Injective h) (hbound : ∀ i, h i ≤ H)
    (v : ℕ → ℕ) (F : (Fin k → ℝ) →ᵇ ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hsupp : Function.support F ⊆ simplex k) :
    Tendsto (fun X : ℕ =>
      preMassMain X (wheel X) (v X) (validVectors k (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) h / massScale δ k X)
      atTop (𝓝 (unitMass k F)) := by
  have hlim := tendsto_sampledMassForm k δ hδ F hF hsupp
  apply hlim.congr'
  filter_upwards [eventually_separates_fixed h hinj hbound, eventually_ge_atTop 1] with X hsep hX
  have hW := (wheel_properties X).1
  have hp : ∀ d ∈ validVectors k (level δ X) (wheel X), ∀ j, 0 < d j :=
    fun d hd => (mem_validVectors_iff.mp hd).1
  have hc : ∀ d ∈ validVectors k (level δ X) (wheel X),
      Nat.Coprime (wheel X) (∏ j, d j) := fun d hd => (mem_validVectors_iff.mp hd).2.2.2
  rw [preMassMain_eq_form hW X (v X) _ _ h hp hc hsep]
  have hX' : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hW' : (0 : ℝ) < wheel X := by exact_mod_cast hW
  have ha : (X : ℝ) / (wheel X : ℝ) ≠ 0 := ne_of_gt (div_pos hX' hW')
  unfold massScale
  rw [mul_assoc]
  exact (mul_div_mul_left _ _ ha).symm

/-- The elementary mass remainder is negligible relative to the natural
mass scale, uniformly for arbitrary moving residue classes and shifts. -/
theorem tendsto_sampled_preMass_error_relative (k : ℕ) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (v : ℕ → ℕ) (h : ℕ → Fin k → ℕ) (F : (Fin k → ℝ) → ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) :
    Tendsto (fun X : ℕ =>
      |preMass X (wheel X) (v X) (validVectors k (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) (h X) -
       preMassMain X (wheel X) (v X) (validVectors k (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) (h X)| / massScale δ k X)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun X : ℕ => 1 / logScale X) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_logScale
  have herr := eventually_sampled_preMass_error_le δ hδ0 hδ k (k + 2) 1 F hF
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop 1] with X hX
    exact div_nonneg (abs_nonneg _) (massScale_pos (by omega)).le
  · filter_upwards [eventually_ge_atTop 1, herr] with X hX herrX
    have hW := wheel_properties X
    have hsize : (wheel X : ℝ) ≤ logScale X ^ (1 : ℕ) := by simpa using hW.2.2
    have hbound := herrX (wheel X) (v X) (h X) hW.1 hsize
    have hscale := (massScale_pos (δ := δ) (k := k) (X := X) (by omega)).le
    exact (div_le_div_of_nonneg_right hbound hscale).trans (mass_remainder_div_scale_le (by omega))

/-- The actual pre-sieved square-weight mass has the expected unit-simplex
limit for any fixed injective tuple and any moving residue class. -/
theorem tendsto_sampled_preMass (k H : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (h : Fin k → ℕ) (hinj : Function.Injective h) (hbound : ∀ i, h i ≤ H)
    (v : ℕ → ℕ) (F : (Fin k → ℝ) →ᵇ ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hsupp : Function.support F ⊆ simplex k) :
    Tendsto (fun X : ℕ =>
      preMass X (wheel X) (v X) (validVectors k (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) h / massScale δ k X)
      atTop (𝓝 (unitMass k F)) := by
  have hmain := tendsto_sampled_preMassMain k H δ hδ h hinj hbound v F hF hsupp
  have habs := tendsto_sampled_preMass_error_relative k δ hδ0 hδ v (fun _ => h) F hF
  have hdiff : Tendsto (fun X : ℕ =>
      (preMass X (wheel X) (v X) (validVectors k (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) h -
       preMassMain X (wheel X) (v X) (validVectors k (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) h) / massScale δ k X)
      atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    apply habs.congr'
    filter_upwards [eventually_ge_atTop 1] with X hX
    simp only [Function.comp_def, abs_div, abs_of_pos (massScale_pos (δ := δ) (k := k) (X := X) (by omega))]
  have hlim := hdiff.add hmain
  have hlim' : Tendsto (fun X : ℕ =>
      (preMass X (wheel X) (v X) (validVectors k (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) h -
       preMassMain X (wheel X) (v X) (validVectors k (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) h) / massScale δ k X +
      preMassMain X (wheel X) (v X) (validVectors k (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) h / massScale δ k X)
      atTop (𝓝 (unitMass k F)) := by simpa only [zero_add] using hlim
  apply hlim'.congr'
  filter_upwards [] with X
  ring

#print axioms mass_remainder_div_scale_le
#print axioms tendsto_sampled_preMassMain
#print axioms tendsto_sampled_preMass_error_relative
#print axioms tendsto_sampled_preMass

end Maynard.PresieveMassLimit
