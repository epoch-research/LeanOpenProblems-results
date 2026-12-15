import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Mellin transforms of truncated logarithmic weights

The cutoff weight `(-log x)^n / n!` for `0 < x ≤ 1` has Mellin transform
`s^(-n-1)` when `Re s > 0`.  This is proved by iterating differentiation
of the Mellin transform of the indicator of `(0,1]`.  Its continuity for
positive exponent is also proved, including at the cutoff point `1`.
-/

open Complex Filter Set MeasureTheory Asymptotics Real
open scoped Topology

namespace GPY.MellinLog

noncomputable def logWeight : ℕ → ℝ → ℂ
  | 0 => (Set.Ioc 0 1).indicator (fun _ => 1)
  | n + 1 => fun x => Real.log x • logWeight n x

theorem logWeight_zero_above (n : ℕ) {x : ℝ} (hx : 1 < x) : logWeight n x = 0 := by
  induction n with
  | zero => simp [logWeight, not_le_of_gt hx]
  | succ n ih => simp [logWeight, ih]

theorem logWeight_on_Ioc (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    logWeight n x = ((Real.log x ^ n : ℝ) : ℂ) := by
  induction n with
  | zero => simp [logWeight, hx]
  | succ n ih => simp [logWeight, ih, Complex.real_smul, pow_succ, mul_comm]

theorem logWeight_locallyIntegrable (n : ℕ) : LocallyIntegrableOn (logWeight n) (Ioi 0) := by
  induction n with
  | zero =>
    exact ((locallyIntegrable_const (1 : ℂ)).indicator measurableSet_Ioc).locallyIntegrableOn _
  | succ n ih =>
    have hlog : ContinuousOn Real.log (Ioi 0) :=
      Real.continuousOn_log.mono (fun x hx => ne_of_gt hx)
    exact LocallyIntegrableOn.continuousOn_smul isOpen_Ioi.isLocallyClosed ih hlog

theorem logWeight_bigO_top (n : ℕ) (a : ℝ) :
    logWeight n =O[atTop] (fun x : ℝ => x ^ (-a)) := by
  apply (isBigO_zero (fun x : ℝ => x ^ (-a)) atTop).congr' _ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact (logWeight_zero_above n hx).symm

theorem logWeight_bigO_zero (n : ℕ) (b : ℝ) (hb : 0 < b) :
    logWeight n =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ (-b)) := by
  induction n generalizing b with
  | zero =>
    apply IsBigO.of_bound 1
    have hsmall : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [self_mem_nhdsWithin, hsmall] with x hx0 hx1
    change 0 < x at hx0
    have hw : logWeight 0 x = 1 := by simp [logWeight, hx0, hx1.le]
    rw [hw, norm_one, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx0 hx1.le (by linarith)
  | succ n ih =>
    have h := isBigO_rpow_zero_log_smul (a := b / 2) (b := b)
      (by linarith) (ih (b / 2) (by positivity))
    exact h

theorem hasMellin_logWeight (n : ℕ) (s : ℂ) (hs : 0 < s.re) :
    HasMellin (logWeight n) s (((-1 : ℂ) ^ n * (n.factorial : ℂ)) * (s⁻¹) ^ (n + 1)) := by
  induction n generalizing s with
  | zero =>
    simpa [logWeight, one_div] using (hasMellin_one_Ioc hs)
  | succ n ih =>
    have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
    have hder := mellin_hasDerivAt_of_isBigO_rpow
      (logWeight_locallyIntegrable n) (logWeight_bigO_top n (s.re + 1)) (by linarith)
      (logWeight_bigO_zero n (s.re / 2) (by positivity)) (by linarith)
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have heq : (fun z : ℂ => mellin (logWeight n) z) =ᶠ[𝓝 s]
        (fun z => ((-1 : ℂ) ^ n * (n.factorial : ℂ)) * (z⁻¹) ^ (n + 1)) := by
      filter_upwards [hopen.mem_nhds hs] with z hz
      exact (ih z hz).2
    have hder' := hder.2.congr_of_eventuallyEq heq.symm
    have hinv := ((hasDerivAt_id s).inv hs0).pow (n + 1)
    have hrat := hinv.const_mul ((-1 : ℂ) ^ n * (n.factorial : ℂ))
    have hval := hder'.unique hrat
    refine ⟨hder.1, ?_⟩
    change mellin (fun t => Real.log t • logWeight n t) s = _
    rw [hval]
    simp only [Pi.inv_apply, id_eq, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      pow_succ, one_div, neg_div]
    field_simp

/-- The normalized positive truncated logarithmic weight. -/
noncomputable def smoothWeight (n : ℕ) (x : ℝ) : ℂ :=
  ((-1 : ℂ) ^ n / (n.factorial : ℂ)) * logWeight n x

theorem smoothWeight_on_Ioc (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    smoothWeight n x = (((-Real.log x) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
  rw [smoothWeight, logWeight_on_Ioc n hx]
  push_cast
  rw [neg_pow]
  ring

theorem smoothWeight_zero_above (n : ℕ) {x : ℝ} (hx : 1 < x) :
    smoothWeight n x = 0 := by
  simp [smoothWeight, logWeight_zero_above n hx]

theorem hasMellin_smoothWeight (n : ℕ) (s : ℂ) (hs : 0 < s.re) :
    HasMellin (smoothWeight n) s ((s⁻¹) ^ (n + 1)) := by
  have h := hasMellin_logWeight n s hs
  have h' := hasMellin_const_smul h.1 (((-1 : ℂ) ^ n) / (n.factorial : ℂ))
  rw [h.2] at h'
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_pow]
    simp
  have hvalue : ((-1 : ℂ) ^ n / (n.factorial : ℂ)) •
      ((-1 : ℂ) ^ n * (n.factorial : ℂ) * s⁻¹ ^ (n + 1)) = s⁻¹ ^ (n + 1) := by
    calc
      _ = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * s⁻¹ ^ (n + 1) := by
        simp only [smul_eq_mul]
        field_simp
      _ = _ := by rw [hsign, one_mul]
  rw [hvalue] at h'
  exact h'

theorem logWeight_zero_outside (n : ℕ) {x : ℝ} (hx : x ∉ Set.Ioc 0 1) :
    logWeight n x = 0 := by
  induction n with
  | zero => simp [logWeight, hx]
  | succ n ih => simp [logWeight, ih]

theorem norm_logWeight_le (n : ℕ) (x : ℝ) :
    ‖logWeight n x‖ ≤ |Real.log x| ^ n := by
  by_cases hx : x ∈ Set.Ioc 0 1
  · rw [logWeight_on_Ioc n hx, Complex.norm_real, Real.norm_eq_abs, abs_pow]
  · rw [logWeight_zero_outside n hx, norm_zero]
    positivity

/-- The cut-off log power is continuous at every positive point once its
exponent is positive, including the endpoint `x = 1`. -/
theorem logWeight_continuousAt (n : ℕ) (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (logWeight n) x := by
  by_cases hxlt : x < 1
  · have hcont : ContinuousAt (fun y : ℝ => ((Real.log y ^ n : ℝ) : ℂ)) x := by
      exact ((Real.continuousAt_log hx.ne').pow n).ofReal
    apply hcont.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx, Iio_mem_nhds hxlt] with y hy0 hy1
    exact logWeight_on_Ioc n ⟨hy0, hy1.le⟩
  · by_cases hxgt : 1 < x
    · apply (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℂ)) x).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hxgt] with y hy
      exact logWeight_zero_above n hy
    · have hx1 : x = 1 := le_antisymm (not_lt.mp hxgt) (not_lt.mp hxlt)
      subst x
      have hone : logWeight n 1 = 0 := by
        rw [logWeight_on_Ioc n (by norm_num)]
        simp [hn.ne']
      have hlim : Tendsto (fun y : ℝ => |Real.log y| ^ n) (𝓝 1) (𝓝 0) := by
        have hcont := ((Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).abs).pow n
        simpa only [Pi.pow_def, Real.log_one, abs_zero, zero_pow hn.ne'] using hcont.tendsto
      change Tendsto (logWeight n) (𝓝 1) (𝓝 (logWeight n 1))
      rw [hone]
      exact squeeze_zero_norm' (Filter.Eventually.of_forall (norm_logWeight_le n)) hlim

theorem smoothWeight_continuousAt (n : ℕ) (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (smoothWeight n) x := by
  unfold smoothWeight
  exact continuousAt_const.mul (logWeight_continuousAt n hn hx)

#print axioms logWeight_locallyIntegrable
#print axioms logWeight_bigO_zero
#print axioms hasMellin_logWeight
#print axioms hasMellin_smoothWeight
#print axioms logWeight_continuousAt
#print axioms smoothWeight_continuousAt

end GPY.MellinLog
