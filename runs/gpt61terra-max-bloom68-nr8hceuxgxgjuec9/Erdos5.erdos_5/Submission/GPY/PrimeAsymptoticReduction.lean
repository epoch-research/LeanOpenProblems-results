import Submission.GPY.PrimeAggregation

/-!
# Prime moment errors vanish under an explicit maximal BV hypothesis

This file carries the verified per-tuple Cauchy bound through the summation
and normalization for both GPY prime moments.  Consequently, under the
separately stated `GPYMaxBV` proposition, it is enough to evaluate the
explicit reduced-root lcm sums.  No proof of BV or of those main-term
asymptotics is claimed.
-/

open Filter Real Finset
open scoped Topology BigOperators

namespace GPY.PrimeAsymptoticReduction

open GPY.Bridge GPY.MomentComponents GPY.BVQuantitative GPY.PrimeAggregation
open GPY.ScaleBounds

/-- A finite relative-error estimate when each tuple-shift prime error has
a `logScale(X)^(-2)` bound. -/
theorem relative_prime_errors_le (eta : ℝ) (heta : 0 ≤ eta)
    (X H R k ell : ℕ) (hX : 1 ≤ X) (hH : 1 ≤ H)
    (hlogR : 1 ≤ Real.log (R : ℝ))
    (hHeta : (H : ℝ) ≤ eta * logScale X)
    (herr : ∀ S ∈ (Finset.Icc 1 H).powersetCard k, ∀ h ∈ Finset.Icc 1 H,
      |primeMoment X R ell h S - primeLocalMain X R ell h S| ≤
        4 * (X : ℝ) / logScale X ^ 2) :
    |(inside X H R k ell - localInside X H R k ell) /
        (baseScale X H R k ell * Real.log (R : ℝ))| ≤
      (4 * eta / massConstant k ell) / logScale X ∧
    |(outside X H R k ell - localOutside X H R k ell) /
        (baseScale X H R k ell * (H : ℝ))| ≤
      (4 / massConstant k ell) / logScale X ^ 2 := by
  let C := massConstant k ell
  let L := logScale X
  let A : ℝ := (H : ℝ) ^ k
  let D : ℝ := 4 * (X : ℝ) / L ^ 2
  have hXp : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hHp : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hC : 0 < C := massConstant_pos k ell
  have hL : 1 ≤ L := logScale_ge_one X
  have hLp : 0 < L := by linarith
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hbase : C * (X : ℝ) * A ≤ baseScale X H R k ell := by
    rw [baseScale_eq]
    have hp : 1 ≤ Real.log (R : ℝ) ^ (k + 2 * ell) := one_le_pow₀ hlogR
    have hn : 0 ≤ C * (X : ℝ) * A := by positivity
    simpa using mul_le_mul_of_nonneg_left hp hn
  have hbase0 : 0 < C * (X : ℝ) * A := by positivity
  have hbasepos : 0 < baseScale X H R k ell := hbase0.trans_le hbase
  have hlogpos : 0 < Real.log (R : ℝ) := by linarith
  have hdenI : C * (X : ℝ) * A ≤ baseScale X H R k ell * Real.log (R : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlogR hbasepos.le
    have hmul' : baseScale X H R k ell ≤ baseScale X H R k ell * Real.log (R : ℝ) := by
      simpa using hmul
    exact hbase.trans hmul'
  have hdenO : C * (X : ℝ) * A * H ≤ baseScale X H R k ell * H :=
    mul_le_mul_of_nonneg_right hbase hHp.le
  have hnum0 : 0 ≤ A * H * D := by positivity
  have hi := inside_local_error_le X H R k ell D hD herr
  have ho := outside_local_error_le X H R k ell D hD herr
  have hi' := div_le_div₀ hnum0 hi hbase0 hdenI
  have hdenO0 : 0 < C * (X : ℝ) * A * H := by positivity
  have ho' := div_le_div₀ hnum0 ho hdenO0 hdenO
  have hi_eq : (A * H * D) / (C * (X : ℝ) * A) =
      (4 / C) * ((H : ℝ) / L ^ 2) := by
    dsimp [D]
    field_simp
    <;> ring
  have ho_eq : (A * H * D) / (C * (X : ℝ) * A * H) =
      (4 / C) / L ^ 2 := by
    dsimp [D]
    field_simp
    <;> ring
  rw [hi_eq] at hi'
  rw [ho_eq] at ho'
  have hHdiv : (H : ℝ) / L ^ 2 ≤ eta / L := by
    apply (div_le_div_iff₀ (pow_pos hLp 2) hLp).2
    have hm := mul_le_mul_of_nonneg_right hHeta hLp.le
    nlinarith
  have hconst : 0 ≤ 4 / C := by positivity
  have hinside := hi'.trans (mul_le_mul_of_nonneg_left hHdiv hconst)
  have hreorder : (4 / C) * (eta / L) = (4 * eta / C) / L := by ring
  rw [hreorder] at hinside
  constructor
  · change |(inside X H R k ell - localInside X H R k ell) /
        (baseScale X H R k ell * Real.log (R : ℝ))| ≤ (4 * eta / C) / L
    rw [abs_div, abs_of_pos (mul_pos hbasepos hlogpos)]
    exact hinside
  · change |(outside X H R k ell - localOutside X H R k ell) /
        (baseScale X H R k ell * (H : ℝ))| ≤ (4 / C) / L ^ 2
    rw [abs_div, abs_of_pos (mul_pos hbasepos hHp)]
    exact ho'

/-- The positive logarithmic scale tends to infinity. -/
theorem tendsto_logScale_atTop : Tendsto (fun X : ℕ => logScale X) atTop atTop := by
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  simpa only [logScale] using tendsto_atTop_add_const_left atTop (1 : ℝ) hlog

/-- The inside and outside prime moment remainders both vanish after their
respective GPY normalizations, assuming the explicit maximal BV proposition. -/
theorem tendsto_prime_errors_of_BV (hBV : GPYMaxBV)
    (eta δ : ℝ) (heta : 0 < eta) (hδ : 0 < δ) (hδq : δ < 1 / 4)
    (k ell : ℕ) :
    Tendsto (fun X : ℕ =>
      (inside X (window eta X) (level δ X) k ell -
        localInside X (window eta X) (level δ X) k ell) /
        (baseScale X (window eta X) (level δ X) k ell *
          Real.log (level δ X : ℝ))) atTop (𝓝 0) ∧
    Tendsto (fun X : ℕ =>
      (outside X (window eta X) (level δ X) k ell -
        localOutside X (window eta X) (level δ X) k ell) /
        (baseScale X (window eta X) (level δ X) k ell *
          (window eta X : ℝ))) atTop (𝓝 0) := by
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hwin : Tendsto (fun X : ℕ => eta * Real.log (X : ℝ)) atTop atTop :=
    hlog.const_mul_atTop heta
  have hlevel := tendsto_log_level_atTop δ hδq
  have hinv : Tendsto (fun X : ℕ => (logScale X)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_logScale_atTop
  have hupperI : Tendsto (fun X : ℕ =>
      (4 * eta / massConstant k ell) / logScale X) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul (4 * eta / massConstant k ell)
  have hupperO : Tendsto (fun X : ℕ =>
      (4 / massConstant k ell) / logScale X ^ 2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, inv_pow] using
      (hinv.pow 2).const_mul (4 / massConstant k ell)
  have hevent : ∀ᶠ X : ℕ in atTop,
      |(inside X (window eta X) (level δ X) k ell -
          localInside X (window eta X) (level δ X) k ell) /
          (baseScale X (window eta X) (level δ X) k ell *
            Real.log (level δ X : ℝ))| ≤
        (4 * eta / massConstant k ell) / logScale X ∧
      |(outside X (window eta X) (level δ X) k ell -
          localOutside X (window eta X) (level δ X) k ell) /
          (baseScale X (window eta X) (level δ X) k ell *
            (window eta X : ℝ))| ≤
        (4 / massConstant k ell) / logScale X ^ 2 := by
    filter_upwards [eventually_ge_atTop 1, hwin.eventually_ge_atTop 1,
      hlevel.eventually_ge_atTop 1,
      eventually_prime_error_le hBV eta δ heta hδ hδq k ell 2] with X hX hW hR hpoint
    have hH : 1 ≤ window eta X := by
      apply Nat.le_floor
      simpa [window] using hW
    have hHeta : (window eta X : ℝ) ≤ eta * logScale X := by
      have hfloor : (window eta X : ℝ) ≤ eta * Real.log (X : ℝ) :=
        Nat.floor_le (mul_nonneg heta.le (Real.log_natCast_nonneg X))
      have hlog : Real.log (X : ℝ) ≤ logScale X := by dsimp [logScale]; linarith
      exact hfloor.trans (mul_le_mul_of_nonneg_left hlog heta.le)
    apply relative_prime_errors_le eta heta.le X (window eta X) (level δ X) k ell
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

/-- Under BV, a limit for the explicit inside local sum transfers to the
actual inside prime moment. -/
theorem inside_limit_of_local_limit (hBV : GPYMaxBV)
    (eta δ : ℝ) (heta : 0 < eta) (hδ : 0 < δ) (hδq : δ < 1 / 4)
    (k ell : ℕ) (c : ℝ)
    (hlocal : Tendsto (fun X : ℕ =>
      localInside X (window eta X) (level δ X) k ell /
        (baseScale X (window eta X) (level δ X) k ell *
          Real.log (level δ X : ℝ))) atTop (𝓝 c)) :
    Tendsto (fun X : ℕ =>
      inside X (window eta X) (level δ X) k ell /
        (baseScale X (window eta X) (level δ X) k ell *
          Real.log (level δ X : ℝ))) atTop (𝓝 c) := by
  have herr := (tendsto_prime_errors_of_BV hBV eta δ heta hδ hδq k ell).1
  have hsum := herr.add hlocal
  simp only [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [] with X
  ring

/-- Under BV, a limit for the explicit outside local sum transfers to the
actual outside prime moment. -/
theorem outside_limit_of_local_limit (hBV : GPYMaxBV)
    (eta δ : ℝ) (heta : 0 < eta) (hδ : 0 < δ) (hδq : δ < 1 / 4)
    (k ell : ℕ) (c : ℝ)
    (hlocal : Tendsto (fun X : ℕ =>
      localOutside X (window eta X) (level δ X) k ell /
        (baseScale X (window eta X) (level δ X) k ell *
          (window eta X : ℝ))) atTop (𝓝 c)) :
    Tendsto (fun X : ℕ =>
      outside X (window eta X) (level δ X) k ell /
        (baseScale X (window eta X) (level δ X) k ell *
          (window eta X : ℝ))) atTop (𝓝 c) := by
  have herr := (tendsto_prime_errors_of_BV hBV eta δ heta hδ hδq k ell).2
  have hsum := herr.add hlocal
  simp only [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [] with X
  ring

#print axioms relative_prime_errors_le
#print axioms tendsto_logScale_atTop
#print axioms tendsto_prime_errors_of_BV
#print axioms inside_limit_of_local_limit
#print axioms outside_limit_of_local_limit

end GPY.PrimeAsymptoticReduction
