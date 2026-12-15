import Submission.GPY.MassRemainder
import Submission.GPY.ScaleBounds

/-!
# The unweighted mass reduces to its local-main-term asymptotic

The elementary unweighted remainder is negligible at GPY's floored level
`R = floor(X^(1/4-δ))`, uniformly over all window subsets.  Thus proving the
asymptotic for `localMass` alone will prove the first component moment; this
file does not assert that difficult local-main-term asymptotic.
-/

open Filter Real Finset
open scoped Topology BigOperators

namespace GPY.MassAsymptoticReduction

open GPY.Bridge GPY.MomentComponents GPY.MassRemainder GPY.ScaleBounds

/-- Explicit relative-error bound at GPY's floored level. -/
theorem relative_mass_error_le (δ : ℝ) (hδ : 0 ≤ δ) (X H k ell : ℕ)
    (hX : 1 ≤ X) (hH : 1 ≤ H) (hlogR : 1 ≤ Real.log (level δ X : ℝ)) :
    |(mass X H (level δ X) k ell - localMass X H (level δ X) k ell) /
        baseScale X H (level δ X) k ell| ≤
      (2 / massConstant k ell) *
        (logScale X ^ (2 * (k + ell) + 3 * k) / Real.sqrt (X : ℝ)) := by
  let R := level δ X
  let C := massConstant k ell
  let L := logScale X
  let A : ℝ := (H : ℝ) ^ k
  let Z : ℝ := Real.sqrt (X : ℝ)
  let m := 2 * (k + ell) + 3 * k
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hC : 0 < C := massConstant_pos k ell
  have hA : 0 < A := by dsimp [A]; positivity
  have hZ : 0 < Z := Real.sqrt_pos.2 hXpos
  have hL : 1 ≤ L := logScale_ge_one X
  have hL0 : 0 ≤ L := by linarith
  have hR1 : 1 ≤ R := by
    by_contra h
    have hR0 : R = 0 := by omega
    change 1 ≤ Real.log (R : ℝ) at hlogR
    rw [hR0] at hlogR
    norm_num at hlogR
  have hR2X : R ^ 2 ≤ X := level_sq_le_X δ hδ X hX
  have hRX : R ≤ X := (Nat.le_self_pow (by norm_num : 2 ≠ 0) R).trans hR2X
  have hR2pos : (0 : ℝ) < (R ^ 2 : ℕ) := by exact_mod_cast (show 0 < R ^ 2 by positivity)
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hlogRX : Real.log (R : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log hRpos (by exact_mod_cast hRX)
  have hlogR2X : Real.log ((R ^ 2 : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log hR2pos (by exact_mod_cast hR2X)
  have hlogR0 : 0 ≤ Real.log (R : ℝ) := Real.log_natCast_nonneg R
  have hlogR2 : 0 ≤ 1 + Real.log ((R ^ 2 : ℕ) : ℝ) := by
    have := Real.log_natCast_nonneg (R ^ 2)
    linarith
  have hlogRle : Real.log (R : ℝ) ≤ L := by dsimp [L, logScale]; linarith
  have hlogR2le : 1 + Real.log ((R ^ 2 : ℕ) : ℝ) ≤ L := by
    dsimp [L, logScale]
    linarith
  have hRroot : ((R ^ 2 : ℕ) : ℝ) ≤ Z := by
    simpa only [Nat.cast_pow] using level_sq_le_sqrt δ hδ X hX
  have hpoly : (Real.log (R : ℝ) ^ (k + ell)) ^ 2 *
      (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ (3 * k) ≤ L ^ m := by
    calc
      _ ≤ (L ^ (k + ell)) ^ 2 * L ^ (3 * k) := by
        gcongr
      _ = L ^ m := by
        dsimp [m]
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
  have hmass : |mass X H R k ell - localMass X H R k ell| ≤
      A * (2 * L ^ m * Z) := by
    have hb := mass_local_error_le X H R k ell
    have hroot0 : 0 ≤ ((R ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc
      _ ≤ A * (2 * (Real.log (R : ℝ) ^ (k + ell)) ^ 2 * (R ^ 2 : ℕ) *
          (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ (3 * k)) := hb
      _ = A * (2 * ((Real.log (R : ℝ) ^ (k + ell)) ^ 2 *
          (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ (3 * k)) * (R ^ 2 : ℕ)) := by ring
      _ ≤ A * (2 * L ^ m * Z) := by gcongr
  have hbase : C * (X : ℝ) * A ≤ baseScale X H R k ell := by
    rw [baseScale_eq]
    have hp : 1 ≤ Real.log (R : ℝ) ^ (k + 2 * ell) := one_le_pow₀ hlogR
    have hn : 0 ≤ C * (X : ℝ) * A := by positivity
    simpa using mul_le_mul_of_nonneg_left hp hn
  have hdpos : 0 < C * (X : ℝ) * A := by positivity
  have hbpos : 0 < baseScale X H R k ell := hdpos.trans_le hbase
  have hnum : 0 ≤ A * (2 * L ^ m * Z) := by positivity
  have hratio := div_le_div₀ hnum hmass hdpos hbase
  have hsqrt : Z ^ 2 = (X : ℝ) := Real.sq_sqrt (Nat.cast_nonneg X)
  have heq : (A * (2 * L ^ m * Z)) / (C * (X : ℝ) * A) =
      (2 / C) * (L ^ m / Z) := by
    rw [← hsqrt]
    field_simp
    <;> ring
  rw [heq] at hratio
  change |(mass X H R k ell - localMass X H R k ell) / baseScale X H R k ell| ≤
    (2 / C) * (L ^ m / Z)
  rw [abs_div, abs_of_pos hbpos]
  exact hratio

/-- For logarithmic windows, the entire elementary unweighted error divided by
the GPY mass scale tends to zero. -/
theorem tendsto_mass_minus_local_div_scale (eta δ : ℝ) (heta : 0 < eta)
    (hδ : 0 ≤ δ) (hδq : δ < 1 / 4) (k ell : ℕ) :
    Tendsto (fun X : ℕ =>
      (mass X (window eta X) (level δ X) k ell -
        localMass X (window eta X) (level δ X) k ell) /
        baseScale X (window eta X) (level δ X) k ell) atTop (𝓝 0) := by
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hwin : Tendsto (fun X : ℕ => eta * Real.log (X : ℝ)) atTop atTop :=
    hlog.const_mul_atTop heta
  have hlevel := tendsto_log_level_atTop δ hδq
  have hupper : Tendsto (fun X : ℕ => (2 / massConstant k ell) *
      (logScale X ^ (2 * (k + ell) + 3 * k) / Real.sqrt (X : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_logScale_pow_div_sqrt (2 * (k + ell) + 3 * k)).const_mul
      (2 / massConstant k ell)
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _) ?_ hupper
  filter_upwards [eventually_ge_atTop 1, hwin.eventually_ge_atTop 1,
    hlevel.eventually_ge_atTop 1] with X hX hW hR
  have hH : 1 ≤ window eta X := by
    apply Nat.le_floor
    simpa [window] using hW
  exact relative_mass_error_le δ hδ X (window eta X) k ell hX hH hR

/-- If the explicit unweighted lcm main term has the predicted limit, then
so does the actual unweighted GPY mass.  Only the premise remains to be
proved analytically. -/
theorem mass_limit_of_local_limit (eta δ : ℝ) (heta : 0 < eta)
    (hδ : 0 ≤ δ) (hδq : δ < 1 / 4) (k ell : ℕ)
    (hlocal : Tendsto (fun X : ℕ =>
      localMass X (window eta X) (level δ X) k ell /
        baseScale X (window eta X) (level δ X) k ell) atTop (𝓝 1)) :
    Tendsto (fun X : ℕ =>
      mass X (window eta X) (level δ X) k ell /
        baseScale X (window eta X) (level δ X) k ell) atTop (𝓝 1) := by
  have herr := tendsto_mass_minus_local_div_scale eta δ heta hδ hδq k ell
  have hsum := herr.add hlocal
  simp only [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [] with X
  ring

#print axioms relative_mass_error_le
#print axioms tendsto_mass_minus_local_div_scale
#print axioms mass_limit_of_local_limit

end GPY.MassAsymptoticReduction
