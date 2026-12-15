import Submission.GPY.CombinedLocalScaling

/-!
# Aggregated remainder limits for finite combined weights

The mass remainder is unconditional.  Assuming maximal Bombieri--Vinogradov,
the inside and outside prime errors also vanish in their respective GPY
normalizations.  The analytic local evaluations and the critical model
coefficients are proved independently in earlier files.
-/

open Filter Real Finset
open scoped Topology BigOperators
set_option maxHeartbeats 9000000
namespace GPY.CombinedMomentErrors
open GPY.Bridge GPY.MomentComponents GPY.ScaleBounds GPY.LocalUniformInput GPY.GallagherAddShift
open GPY.CombinedMoments GPY.CombinedAsymptoticErrors GPY.CombinedLocalScaling
open GPY.BVQuantitative GPY.PrimeAsymptoticReduction

/-- A simple lower bound on the common normalization. -/
theorem combinedBase_ge (X H R k : ℕ) (hlogR : 1 ≤ Real.log (R : ℝ)) :
    (X : ℝ) * (H : ℝ) ^ k ≤ combinedBase X H R k := by
  unfold combinedBase
  have hp : 1 ≤ Real.log (R : ℝ) ^ k := one_le_pow₀ hlogR
  have hn : 0 ≤ (X : ℝ) * (H : ℝ) ^ k := by positivity
  simpa using mul_le_mul_of_nonneg_left hp hn

/-- A uniform bound on each tuple's unweighted error controls the normalized
aggregate mass error. -/
theorem relative_combined_mass_error_le (X H R k : ℕ) (I : Finset ℕ)
    (degree : ℕ → ℕ) (c : ℕ → ℝ) (hX : 1 ≤ X) (hH : 1 ≤ H)
    (hlogR : 1 ≤ Real.log (R : ℝ)) (m : ℕ)
    (herr : ∀ S ∈ (Finset.Icc 1 H).powersetCard k,
      |(∑ n ∈ Finset.Ioc X (2 * X), (GPY.MixedCombination.combinedTruncated R S I degree c n) ^ 2) -
        GPY.Unweighted.unweightedMain X R S (GPY.MixedCombination.combinedCoefficient R S I degree c)| ≤
          2 * logScale X ^ m * Real.sqrt (X : ℝ)) :
    |(combinedMass X H R k I degree c - combinedLocalMass X H R k I degree c) /
        combinedBase X H R k| ≤
      2 * (logScale X ^ m / Real.sqrt (X : ℝ)) := by
  let L := logScale X
  let A : ℝ := (H : ℝ) ^ k
  let Z : ℝ := Real.sqrt (X : ℝ)
  let D : ℝ := 2 * L ^ m * Z
  have hXp : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hHp : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hA : 0 < A := by dsimp [A]; positivity
  have hZ : 0 < Z := Real.sqrt_pos.2 hXp
  have hL : 1 ≤ L := logScale_ge_one X
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hmass := combined_mass_local_error_le X H R k I degree c D hD herr
  have hbase := combinedBase_ge X H R k hlogR
  have hden : 0 < (X : ℝ) * A := by positivity
  have hbasepos : 0 < combinedBase X H R k := hden.trans_le hbase
  have hnum : 0 ≤ A * D := by positivity
  have hratio := div_le_div₀ hnum hmass hden hbase
  have hsqrt : Z ^ 2 = (X : ℝ) := Real.sq_sqrt (Nat.cast_nonneg X)
  have heq : (A * D) / ((X : ℝ) * A) = 2 * (L ^ m / Z) := by
    dsimp [D]
    rw [← hsqrt]
    field_simp
    <;> ring
  rw [heq] at hratio
  rw [abs_div, abs_of_pos hbasepos]
  exact hratio

/-- Uniform per-tuple prime errors give normalized inside and outside error
bounds.  The crude inside count costs one window factor. -/
theorem relative_combined_prime_errors_le (eta : ℝ) (heta : 0 ≤ eta)
    (X H R k : ℕ) (I : Finset ℕ) (degree : ℕ → ℕ) (c : ℕ → ℝ)
    (hX : 1 ≤ X) (hH : 1 ≤ H) (hlogR : 1 ≤ Real.log (R : ℝ))
    (hHeta : (H : ℝ) ≤ eta * logScale X)
    (herr : ∀ S ∈ (Finset.Icc 1 H).powersetCard k, ∀ h ∈ Finset.Icc 1 H,
      |GPY.CombinedRemainder.generalPrimeMoment X R h S (GPY.MixedCombination.combinedCoefficient R S I degree c) -
        GPY.CombinedRemainder.generalPrimeLocal X R h S (GPY.MixedCombination.combinedCoefficient R S I degree c)| ≤
          4 * (X : ℝ) / logScale X ^ 2) :
    |(combinedInside X H R k I degree c - combinedLocalInside X H R k I degree c) /
        (combinedBase X H R k * Real.log (R : ℝ))| ≤ 4 * eta / logScale X ∧
    |(combinedOutside X H R k I degree c - combinedLocalOutside X H R k I degree c) /
        (combinedBase X H R k * (H : ℝ))| ≤ 4 / logScale X ^ 2 := by
  let L := logScale X
  let A : ℝ := (H : ℝ) ^ k
  let D : ℝ := 4 * (X : ℝ) / L ^ 2
  have hXp : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hHp : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hL : 1 ≤ L := logScale_ge_one X
  have hLp : 0 < L := by linarith
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hbase : (X : ℝ) * A ≤ combinedBase X H R k := combinedBase_ge X H R k hlogR
  have hbase0 : 0 < (X : ℝ) * A := by positivity
  have hbasepos : 0 < combinedBase X H R k := hbase0.trans_le hbase
  have hlogpos : 0 < Real.log (R : ℝ) := by linarith
  have hdenI : (X : ℝ) * A ≤ combinedBase X H R k * Real.log (R : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlogR hbasepos.le
    have hmul' : combinedBase X H R k ≤ combinedBase X H R k * Real.log (R : ℝ) := by
      simpa using hmul
    exact hbase.trans hmul'
  have hdenO : (X : ℝ) * A * H ≤ combinedBase X H R k * H :=
    mul_le_mul_of_nonneg_right hbase hHp.le
  have hnum0 : 0 ≤ A * H * D := by positivity
  have hi := combined_inside_local_error_le X H R k I degree c D hD herr
  have ho := combined_outside_local_error_le X H R k I degree c D hD herr
  have hi' := div_le_div₀ hnum0 hi hbase0 hdenI
  have hdenO0 : 0 < (X : ℝ) * A * H := by positivity
  have ho' := div_le_div₀ hnum0 ho hdenO0 hdenO
  have hi_eq : (A * H * D) / ((X : ℝ) * A) = 4 * ((H : ℝ) / L ^ 2) := by
    dsimp [D]
    field_simp
    <;> ring
  have ho_eq : (A * H * D) / ((X : ℝ) * A * H) = 4 / L ^ 2 := by
    dsimp [D]
    field_simp
    <;> ring
  rw [hi_eq] at hi'
  rw [ho_eq] at ho'
  have hHdiv : (H : ℝ) / L ^ 2 ≤ eta / L := by
    apply (div_le_div_iff₀ (pow_pos hLp 2) hLp).2
    have hm := mul_le_mul_of_nonneg_right hHeta hLp.le
    nlinarith
  have hinside := hi'.trans (mul_le_mul_of_nonneg_left hHdiv (by norm_num : (0 : ℝ) ≤ 4))
  have hreorder : 4 * (eta / L) = 4 * eta / L := by ring
  rw [hreorder] at hinside
  constructor
  · rw [abs_div, abs_of_pos (mul_pos hbasepos hlogpos)]
    exact hinside
  · rw [abs_div, abs_of_pos (mul_pos hbasepos hHp)]
    exact ho'

/-- The normalized mass remainder tends to zero unconditionally. -/
theorem tendsto_combined_mass_error (eta δ : ℝ) (heta : 0 < eta)
    (hδ : 0 ≤ δ) (hδq : δ < 1 / 4) (k : ℕ) (I : Finset ℕ)
    (degree : ℕ → ℕ) (c : ℕ → ℝ) :
    Tendsto (fun X : ℕ =>
      (combinedMass X (window eta X) (level δ X) k I degree c -
        combinedLocalMass X (window eta X) (level δ X) k I degree c) /
        combinedBase X (window eta X) (level δ X) k) atTop (𝓝 0) := by
  let m := 2 * (k + 1) + 3 * k
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hwin : Tendsto (fun X : ℕ => eta * Real.log (X : ℝ)) atTop atTop := hlog.const_mul_atTop heta
  have hlevel := tendsto_log_level_atTop δ hδq
  have hupper : Tendsto (fun X : ℕ => 2 * (logScale X ^ m / Real.sqrt (X : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_logScale_pow_div_sqrt m).const_mul 2
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _) ?_ hupper
  filter_upwards [eventually_ge_atTop 1, hwin.eventually_ge_atTop 1, hlevel.eventually_ge_atTop 1,
    eventually_combined_unweighted_error δ hδ hδq k I degree c] with X hX hW hR herr
  have hH : 1 ≤ window eta X := by
    apply Nat.le_floor
    simpa [window] using hW
  apply relative_combined_mass_error_le X (window eta X) (level δ X) k I degree c hX hH hR m
  intro S hS
  exact herr S (Finset.mem_powersetCard.mp hS).2

/-- Under maximal BV the normalized combined inside and outside errors tend
to zero. -/
theorem tendsto_combined_prime_errors (hBV : GPYMaxBV)
    (eta δ : ℝ) (heta : 0 < eta) (hδ : 0 < δ) (hδq : δ < 1 / 4) (k : ℕ)
    (I : Finset ℕ) (degree : ℕ → ℕ) (c : ℕ → ℝ) :
    Tendsto (fun X : ℕ =>
      (combinedInside X (window eta X) (level δ X) k I degree c -
        combinedLocalInside X (window eta X) (level δ X) k I degree c) /
        (combinedBase X (window eta X) (level δ X) k * Real.log (level δ X : ℝ))) atTop (𝓝 0) ∧
    Tendsto (fun X : ℕ =>
      (combinedOutside X (window eta X) (level δ X) k I degree c -
        combinedLocalOutside X (window eta X) (level δ X) k I degree c) /
        (combinedBase X (window eta X) (level δ X) k * (window eta X : ℝ))) atTop (𝓝 0) := by
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hwin : Tendsto (fun X : ℕ => eta * Real.log (X : ℝ)) atTop atTop := hlog.const_mul_atTop heta
  have hlevel := tendsto_log_level_atTop δ hδq
  have hinv : Tendsto (fun X : ℕ => (logScale X)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_logScale_atTop
  have hupperI : Tendsto (fun X : ℕ => (4 * eta) / logScale X) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul (4 * eta)
  have hupperO : Tendsto (fun X : ℕ => (4 : ℝ) / logScale X ^ 2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, inv_pow] using (hinv.pow 2).const_mul (4 : ℝ)
  have hevent : ∀ᶠ X : ℕ in atTop,
      |(combinedInside X (window eta X) (level δ X) k I degree c -
          combinedLocalInside X (window eta X) (level δ X) k I degree c) /
          (combinedBase X (window eta X) (level δ X) k * Real.log (level δ X : ℝ))| ≤
        4 * eta / logScale X ∧
      |(combinedOutside X (window eta X) (level δ X) k I degree c -
          combinedLocalOutside X (window eta X) (level δ X) k I degree c) /
          (combinedBase X (window eta X) (level δ X) k * (window eta X : ℝ))| ≤
        4 / logScale X ^ 2 := by
    filter_upwards [eventually_ge_atTop 1, hwin.eventually_ge_atTop 1,
      hlevel.eventually_ge_atTop 1,
      eventually_combined_prime_error hBV eta δ heta hδ hδq k 2 I degree c] with X hX hW hR hpoint
    have hH : 1 ≤ window eta X := by
      apply Nat.le_floor
      simpa [window] using hW
    have hHeta : (window eta X : ℝ) ≤ eta * logScale X := by
      have hfloor : (window eta X : ℝ) ≤ eta * Real.log (X : ℝ) :=
        Nat.floor_le (mul_nonneg heta.le (Real.log_natCast_nonneg X))
      have hlog' : Real.log (X : ℝ) ≤ logScale X := by dsimp [logScale]; linarith
      exact hfloor.trans (mul_le_mul_of_nonneg_left hlog' heta.le)
    apply relative_combined_prime_errors_le eta heta.le X (window eta X) (level δ X) k I degree c
      hX hH hR hHeta
    intro S hS h hh
    have hScard := (Finset.mem_powersetCard.mp hS).2
    have hhle := (Finset.mem_Icc.mp hh).2
    exact hpoint S hScard h hhle
  constructor
  · apply (tendsto_zero_iff_abs_tendsto_zero _).2
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _) ?_ hupperI
    filter_upwards [hevent] with X hX
    exact hX.1
  · apply (tendsto_zero_iff_abs_tendsto_zero _).2
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _) ?_ hupperO
    filter_upwards [hevent] with X hX
    exact hX.2

#print axioms combinedBase_ge
#print axioms relative_combined_mass_error_le
#print axioms relative_combined_prime_errors_le
#print axioms tendsto_combined_mass_error
#print axioms tendsto_combined_prime_errors
end GPY.CombinedMomentErrors
