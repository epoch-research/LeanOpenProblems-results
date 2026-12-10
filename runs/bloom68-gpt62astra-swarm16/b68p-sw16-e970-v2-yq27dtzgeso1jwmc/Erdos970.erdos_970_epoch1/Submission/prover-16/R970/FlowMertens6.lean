import Submission.R970.FlowBase6

/-!
# First-Mertens estimates on log-prime bands

`band t Y` uses an open lower endpoint and a closed upper endpoint.  We sum
by parts directly in the log variable, so there is no need for an estimate
on shrinking intervals of primes.
-/

namespace Flow6
open Finset Real MeasureTheory
noncomputable section

/-- The mass of `(t,Y]` is exactly the difference of cumulative masses. -/
theorem band_mass_eq {t Y : ℝ} (htY : t ≤ Y) :
    (∑ p ∈ band t Y, ell p * wt p) = cum Y - cum t := by
  have hsub : upto t ⊆ upto Y := fun p hp ↦
    mem_upto.mpr ⟨(mem_upto.mp hp).1, (mem_upto.mp hp).2.trans htY⟩
  have heq : band t Y = upto Y \ upto t := by
    ext p
    simp only [mem_band, mem_sdiff, mem_upto]
    constructor
    · rintro ⟨hp, htp, hpY⟩
      exact ⟨⟨hp, hpY⟩, fun h ↦ htp.not_ge h.2⟩
    · rintro ⟨⟨hp, hpY⟩, hn⟩
      exact ⟨hp, lt_of_not_ge (fun h ↦ hn ⟨hp, h⟩), hpY⟩
  rw [heq, Finset.sum_sdiff_eq_sub hsub, cum, cum]

/-- Unweighted (in log-mass) first-Mertens estimate on the whole band. -/
theorem band_mass_error {C t Y : ℝ} (hM : MassError C) (ht : 0 ≤ t) (htY : t ≤ Y) :
    |(∑ p ∈ band t Y, ell p * wt p) - (Y-t)| ≤ 2*C := by
  rw [band_mass_eq htY, show cum Y - cum t - (Y-t) = (cum Y-Y) - (cum t-t) by ring]
  linarith only [abs_sub (cum Y-Y) (cum t-t), hM Y (ht.trans htY), hM t ht]

/-- Integrate a finite band prefix by integrating each atom from its own
logarithm to the right endpoint.  The `Ici` indicator includes the atom at
its logarithm, just as `band` does at its upper endpoint. -/
private theorem integrate_band_prefix {t Y : ℝ} (htY : t ≤ Y) (a : ℕ → ℝ)
    {k : ℝ → ℝ} (hk : IntervalIntegrable k volume t Y) :
    IntervalIntegrable (fun x ↦ (∑ p ∈ band t x, a p) * k x) volume t Y ∧
    (∫ x in t..Y, (∑ p ∈ band t x, a p) * k x) =
      ∑ p ∈ band t Y, a p * ∫ x in (ell p)..Y, k x := by
  classical
  let I (p : ℕ) := (Set.Ici (ell p)).indicator (fun x ↦ a p * k x)
  have hprefix {x : ℝ} (hx : x ≤ Y) : (band t Y).filter (ell · ≤ x) = band t x := by
    ext p
    simp only [mem_filter, mem_band]
    exact ⟨fun ⟨⟨hp, htp, _⟩, hpx⟩ ↦ ⟨hp, htp, hpx⟩,
      fun ⟨hp, htp, hpx⟩ ↦ ⟨⟨hp, htp, hpx.trans hx⟩, hpx⟩⟩
  have heq {x : ℝ} (hx : x ≤ Y) :
      (∑ p ∈ band t x, a p) * k x = ∑ p ∈ band t Y, I p x := by
    rw [← hprefix hx, Finset.sum_mul, sum_filter]
    simp only [I, Set.indicator_apply, Set.mem_Ici]
  have hi (p : ℕ) : IntervalIntegrable (I p) volume t Y :=
    intervalIntegrable_iff.mpr ((hk.const_mul (a p)).def'.indicator measurableSet_Ici)
  constructor
  · apply (intervalIntegrable_congr (g := ∑ p ∈ band t Y, I p) ?_).mpr
      (IntervalIntegrable.sum (band t Y) fun p _ ↦ hi p)
    rw [Set.uIoc_of_le htY]
    exact fun x hx ↦ (heq hx.2).trans (Finset.sum_apply _ _ _).symm
  · calc
      _ = ∫ x in t..Y, ∑ p ∈ band t Y, I p x := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le htY]
        exact fun x hx ↦ heq hx.2
      _ = ∑ p ∈ band t Y, ∫ x in t..Y, I p x :=
        intervalIntegral.integral_finsetSum fun p _ ↦ hi p
      _ = _ := by
        refine sum_congr rfl fun p hp ↦ ?_
        rcases mem_band.mp hp with ⟨_, htp, hpY⟩
        have hinter : Set.Ici (ell p) ∩ Set.Ioc t Y = Set.Icc (ell p) Y := by
          ext x
          exact ⟨fun ⟨h₁, _, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, htp.trans_le h₁, h₂⟩⟩
        dsimp only [I]
        rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le htY,
          intervalIntegral.integral_of_le hpY, integral_indicator measurableSet_Ici,
          Measure.restrict_restrict measurableSet_Ici, hinter, integral_Icc_eq_integral_Ioc]

/-- Negative derivative of `x ↦ 1/x²` on the positive half-line. -/
private def kernel (x : ℝ) : ℝ := 2 * x ^ (-3 : ℤ)

private theorem kernel_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable kernel volume a b :=
  (intervalIntegral.intervalIntegrable_zpow (n := -3) (Or.inr (Set.notMem_uIcc_of_lt ha hb))).const_mul 2

private theorem kernel_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x in a..b, kernel x) = 1/a^2 - 1/b^2 := by
  simp only [kernel, intervalIntegral.integral_const_mul,
    integral_zpow (n := -3) (Or.inr ⟨by decide, Set.notMem_uIcc_of_lt ha hb⟩)]
  norm_num
  ring

/-- The continuous comparison has exactly `1/t - 1/Y` as its main term. -/
private theorem linear_kernel {t Y : ℝ} (ht : 0 < t) (hY : 0 < Y) :
    (Y-t)/Y^2 + (∫ x in t..Y, (x-t) * kernel x) = 1/t - 1/Y := by
  have hz : (0:ℝ) ∉ Set.uIcc t Y := Set.notMem_uIcc_of_lt ht hY
  have heq (x : ℝ) : (x-t)*kernel x = 2*x^(-2:ℤ) - t*kernel x := by
    by_cases hx : x = 0
    · simp [hx, kernel]
    · simp [kernel, zpow_neg]; field_simp
  simp_rw [heq]
  rw [intervalIntegral.integral_sub
      ((intervalIntegral.intervalIntegrable_zpow (n := -2) (Or.inr hz)).const_mul 2)
      ((kernel_integrable ht hY).const_mul t),
    intervalIntegral.integral_const_mul, integral_zpow (n := -2) (Or.inr ⟨by decide, hz⟩),
    intervalIntegral.integral_const_mul, kernel_integral ht hY]
  norm_num
  field_simp
  ring

/-- Sharp first inverse-log band estimate, valid already for `0 < t`. -/
theorem band_wt_div_ell_error_sharp {C t Y : ℝ} (hM : MassError C) (ht : 0 < t) (htY : t ≤ Y) :
    |(∑ p ∈ band t Y, wt p / ell p) - (1/t - 1/Y)| ≤ 2*C/t^2 := by
  have hY := ht.trans_le htY
  let M (x : ℝ) := ∑ p ∈ band t x, ell p * wt p
  have herr {x : ℝ} (hx : t ≤ x) : |M x - (x-t)| ≤ 2*C := band_mass_error hM ht.le hx
  have hk := kernel_integrable ht hY
  obtain ⟨hint, hpre⟩ := integrate_band_prefix htY (fun p ↦ ell p * wt p) hk
  have hparts : (∑ p ∈ band t Y, wt p / ell p) =
      M Y / Y^2 + ∫ x in t..Y, M x * kernel x := by
    change _ = (∑ p ∈ band t Y, ell p * wt p) / Y^2 + _
    rw [show (∫ x in t..Y, M x * kernel x) = _ from hpre,
      Finset.sum_div, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    have hp0 := ht.trans (mem_band.mp hp).2.1
    rw [kernel_integral hp0 hY]
    field_simp
    ring
  have hlinInt : IntervalIntegrable (fun x ↦ (x-t) * kernel x) volume t Y :=
    hk.continuousOn_mul (continuousOn_id.sub continuousOn_const)
  have hdiff : |(∫ x in t..Y, M x * kernel x) - ∫ x in t..Y, (x-t) * kernel x| ≤
      (2*C) * (1/t^2 - 1/Y^2) := by
    rw [← intervalIntegral.integral_sub hint hlinInt, ← kernel_integral ht hY,
      ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le htY (Filter.Eventually.of_forall ?_)
        (hk.const_mul (2*C))
    intro x hx
    have hx0 := ht.trans hx.1
    have hk0 : 0 ≤ kernel x := by unfold kernel; positivity
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg hk0]
    exact mul_le_mul_of_nonneg_right (herr hx.1.le) hk0
  calc
    _ = |(M Y - (Y-t))/Y^2 + ((∫ x in t..Y, M x * kernel x) - ∫ x in t..Y, (x-t) * kernel x)| := by
      rw [hparts, ← linear_kernel ht hY, sub_div]
      congr 1
      ring
    _ ≤ |(M Y - (Y-t))/Y^2| + |(∫ x in t..Y, M x * kernel x) - ∫ x in t..Y, (x-t) * kernel x| :=
      abs_add_le ..
    _ ≤ (2*C)/Y^2 + (2*C)*(1/t^2 - 1/Y^2) := by
      rw [abs_div, abs_of_nonneg (sq_nonneg Y)]
      exact add_le_add (div_le_div_of_nonneg_right (herr htY) (sq_nonneg Y)) hdiff
    _ = _ := by ring

/-- Uniform version with a convenient absolute constant. -/
theorem band_wt_div_ell_error {C t Y : ℝ} (hC : 0 ≤ C) (hM : MassError C) (ht : 1 ≤ t) (htY : t ≤ Y) :
    |(∑ p ∈ band t Y, wt p / ell p) - (1/t - 1/Y)| ≤ 10*(C+1)/t^2 :=
  (band_wt_div_ell_error_sharp hM (by linarith) htY).trans
    (div_le_div_of_nonneg_right (by linarith) (sq_nonneg t))

/-- A second inverse-log factor costs at most `1/t` on the band. -/
theorem band_wt_div_ell_sq_le {C t Y : ℝ} (hC : 0 ≤ C) (hM : MassError C) (ht : 1 ≤ t) (htY : t ≤ Y) :
    (∑ p ∈ band t Y, wt p / (ell p)^2) ≤ 10*(C+1)/t^2 := by
  have ht0 : 0 < t := by linarith
  have hY := ht0.trans_le htY
  calc
    _ ≤ (∑ p ∈ band t Y, wt p / ell p)/t := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have htp := (mem_band.mp hp).2.1
      have hp0 := ht0.trans htp
      rw [pow_two, ← div_div]
      apply div_le_div_of_nonneg_left _ ht0 htp.le
      unfold wt
      positivity
    _ ≤ (1/t + 2*C/t^2)/t := by
      apply div_le_div_of_nonneg_right _ ht0.le
      linarith only [(abs_le.mp (band_wt_div_ell_error_sharp hM ht0 htY)).2,
        show 0 ≤ 1/Y by positivity]
    _ = (1+2*C/t)/t^2 := by field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg t)
      linarith only [div_le_self (show 0 ≤ 2*C by positivity) ht, hC]

/-- Pass from the integer first-Mertens estimate to logarithmic cutoffs,
including all small `x ≥ 0`.  With `N = ⌊exp x⌋₊` the prime sum is the same,
and `exp x / 2 < N ≤ exp x` bounds the rounding loss. -/
theorem massError_of_primesLE {C : ℝ}
    (h : ∀ N : ℕ, 0 < N → |(∑ p ∈ N.primesLE, Real.log p / p) - Real.log N| ≤ C) :
    MassError (C+2) := by
  intro x hx
  let N := ⌊Real.exp x⌋₊
  have he := Real.one_le_exp_iff.mpr hx
  have hN : 0 < N := Nat.floor_pos.mpr he
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hlo : (N:ℝ) ≤ Real.exp x := Nat.floor_le (Real.exp_pos x).le
  have hhalf : Real.exp x / 2 < (N:ℝ) := Nat.div_two_lt_floor he
  have hlog : Real.log N ≤ x := (Real.log_le_iff_le_exp hN').mpr hlo
  have hround : |Real.log N - x| ≤ 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hlog)]
    have heN : Real.exp x ≤ 2 * (N:ℝ) := by linarith only [hhalf]
    have hh := Real.log_le_log (Real.exp_pos x) heN
    rw [Real.log_exp, Real.log_mul (by norm_num) hN'.ne'] at hh
    linarith only [hh, Real.log_le_sub_one_of_pos (x := 2) (by norm_num)]
  have hmass : |cum x - Real.log N| ≤ C := by
    simpa only [cum, upto, ell, wt, N, div_eq_mul_inv] using h N hN
  exact (abs_sub_le (cum x) (Real.log N) x).trans (add_le_add hmass hround)

end
end Flow6
