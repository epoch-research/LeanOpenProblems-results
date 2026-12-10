import Mathlib

/-!
# Uniform estimates for Dirichlet L-functions on the Landau–Siegel disk

For a nonprincipal character modulo `q`, its summatory function is bounded
both by the number of terms and by `q` (complete periods sum to zero).
Abel summation on `1 < re s` and uniqueness of analytic continuation then
give an absolutely convergent integral on `0 < re s`.
-/

namespace SiegelDisk

open Finset Filter MeasureTheory Asymptotics
open scoped Topology

variable {q : ℕ}

/-- The sum of `χ(k)` for `1 ≤ k ≤ n`. -/
noncomputable def charSum (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  ∑ k ∈ Icc 1 n, χ k

/-- Each summand has norm at most one. -/
theorem norm_charSum_le_length (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖charSum χ n‖ ≤ n := by
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_card_nsmul (Icc 1 n) (fun k : ℕ ↦ ‖χ k‖) 1 (fun k _ ↦ χ.norm_le_one k)

private lemma charSum_eq_range (χ : DirichletCharacter ℂ q) (n : ℕ) :
    charSum χ n = ∑ k ∈ range n, χ ((k : ZMod q) + 1) := by
  induction n with
  | zero => simp [charSum]
  | succ n ih =>
    rw [charSum, sum_Icc_succ_top (by omega), sum_range_succ, ← charSum, ih, Nat.cast_succ]

variable [NeZero q]

private lemma charSum_periodic {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    Function.Periodic (charSum χ) q := by
  have hzero : ∑ k ∈ range q, χ ((k : ZMod q) + 1) = 0 := calc
    _ = ∑ a : ZMod q, χ (a + 1) := by
      apply sum_bij' (fun (k : ℕ) _ ↦ (k : ZMod q)) (fun a _ ↦ a.val)
      · simp
      · exact fun a _ ↦ mem_range.mpr a.val_lt
      · exact fun _ hk ↦ ZMod.val_natCast_of_lt (mem_range.mp hk)
      · exact fun a _ ↦ ZMod.natCast_zmod_val a
      · intros; rfl
    _ = ∑ a : ZMod q, χ a := Equiv.sum_comp (Equiv.addRight (1 : ZMod q)) χ
    _ = 0 := χ.sum_eq_zero_of_ne_one hχ
  intro n
  rw [add_comm n q, charSum_eq_range, sum_range_add, hzero, zero_add, charSum_eq_range]
  simp

/-- Complete periods contribute zero; only the final incomplete period costs anything. -/
theorem norm_charSum_le_modulus {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (n : ℕ) :
    ‖charSum χ n‖ ≤ q := by
  have he : charSum χ n = charSum χ (n % q) := calc
    _ = charSum χ (n % q + (n / q) * q) := by rw [Nat.mul_comm (n / q), Nat.mod_add_div]
    _ = _ := (charSum_periodic hχ).nat_mul (n / q) (n % q)
  rw [he]
  exact (norm_charSum_le_length χ _).trans (by exact_mod_cast (Nat.mod_lt n (NeZero.pos q)).le)

/-- Cutoff used in the Mellin transform. Its value at the endpoint is immaterial. -/
private noncomputable def cutoff (χ : DirichletCharacter ℂ q) : ℝ → ℂ :=
  (Set.Ioi 1).indicator (fun t ↦ charSum χ ⌊t⌋₊)

omit [NeZero q] in
private lemma mellin_cutoff_neg (χ : DirichletCharacter ℂ q) (s : ℂ) :
    mellin (cutoff χ) (-s) =
      ∫ t in Set.Ioi (1 : ℝ), charSum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1)) := by
  simp only [mellin, cutoff, smul_eq_mul, ← Set.indicator_mul_right (Set.Ioi (1 : ℝ))
    (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1)) (fun t ↦ charSum χ ⌊t⌋₊),
    setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (zero_le_one : (0 : ℝ) ≤ 1))]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [show -s - 1 = -(s + 1) by ring, mul_comm]

private lemma differentiableAt_mellin_cutoff_neg {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (mellin (cutoff χ)) (-s) := by
  have hb (t : ℝ) : ‖cutoff χ t‖ ≤ q :=
    (norm_indicator_le_norm_self _ t).trans (norm_charSum_le_modulus hχ _)
  have hm : Measurable (cutoff χ) :=
    ((measurable_of_countable (charSum χ)).comp Nat.measurable_floor).indicator measurableSet_Ioi
  apply mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := (-s).re - 1)
  · exact (locallyIntegrableOn_const (q : ℝ)).mono hm.aestronglyMeasurable
      (.of_forall fun t ↦ by simpa using hb t)
  · exact isBigO_iff.mpr ⟨q, .of_forall fun t ↦ by simpa using hb t⟩
  · simpa using hs
  · apply (isBigO_zero _ _).congr' _ EventuallyEq.rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht
    exact (Set.indicator_of_notMem (s := Set.Ioi 1) (not_lt.mpr (Set.mem_Iio.mp ht).le) _).symm
  · linarith

/-- Abel's integral formula for the *continued* L-function throughout `0 < re s`.
This does not require absolute convergence of the original Dirichlet series there. -/
theorem LFunction_eq_charSum_integral {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) : χ.LFunction s =
      s * ∫ t in Set.Ioi (1 : ℝ), charSum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1)) := by
  rw [← mellin_cutoff_neg]
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (g := fun z ↦ z * mellin (cutoff χ) (-z))
    ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hU)
    (DifferentiableOn.analyticOnNhd ?_ hU) (convex_halfSpace_re_gt 0).isPreconnected
    (z₀ := 2) (by norm_num) ?_ hs
  · intro z hz
    exact (differentiableAt_id.mul ((differentiableAt_mellin_cutoff_neg hχ hz).comp z
      differentiableAt_id.neg)).differentiableWithinAt
  · have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hV] with z hz
    rw [χ.LFunction_eq_LSeries hz, mellin_cutoff_neg]
    apply LSeries_eq_mul_integral (r := 0) _ le_rfl (zero_lt_one.trans hz)
      (χ.LSeriesSummable_of_one_lt_re hz)
    exact isBigO_iff.mpr ⟨q, .of_forall fun n ↦ by simpa [charSum] using norm_charSum_le_modulus hχ n⟩

/-- Absolute integrability of the Abel integrand on every positive tail. -/
theorem integrableOn_charSum_mul_cpow {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ charSum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))) (Set.Ioi c) := by
  have he : (-(s + 1)).re < -1 := by
    simp only [Complex.neg_re, Complex.add_re, Complex.one_re]; linarith
  exact (integrableOn_Ioi_cpow_of_lt he hc).bdd_mul
    (((measurable_of_countable (charSum χ)).comp Nat.measurable_floor).aestronglyMeasurable)
    (.of_forall fun _ ↦ norm_charSum_le_modulus hχ _)

omit [NeZero q] in
private lemma norm_charSum_mul_cpow (χ : DirichletCharacter ℂ q) (s : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖charSum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))‖ = ‖charSum χ ⌊t⌋₊‖ * t ^ (-(s.re + 1)) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.neg_re, Complex.add_re,
    Complex.one_re]

/-- The tail majorant obtained by discarding complete periods. -/
theorem norm_charSum_integral_tail_le {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) {c : ℝ} (hc : 0 < c) :
    ‖∫ t in Set.Ioi c, charSum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))‖ ≤ q * (c ^ (-s.re) / s.re) := by
  have he : -(s.re + 1) < -1 := by linarith
  calc
    _ ≤ ∫ t in Set.Ioi c, (q : ℝ) * t ^ (-(s.re + 1)) := by
      apply norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt he hc).const_mul _)
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := c))] with t ht
      rw [norm_charSum_mul_cpow χ s (hc.trans ht)]
      exact mul_le_mul_of_nonneg_right (norm_charSum_le_modulus hχ _) (Real.rpow_nonneg (hc.trans ht).le _)
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt he hc, show -(s.re + 1) + 1 = -s.re by ring,
        neg_div_neg_eq]

/-- Half-plane estimate with explicit dependence on the complex argument. -/
theorem norm_LFunction_le_of_re_pos {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) : ‖χ.LFunction s‖ ≤ ‖s‖ * (q / s.re) := by
  rw [LFunction_eq_charSum_integral hχ hs, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
  simpa [div_eq_mul_inv] using norm_charSum_integral_tail_le hχ hs zero_lt_one

/-- On the closed disk `|s-2| ≤ 3/2` one may take the absolute bound `7q`. -/
theorem norm_LFunction_le_on_closedBall {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hs : s ∈ Metric.closedBall (2 : ℂ) (3 / 2)) : ‖χ.LFunction s‖ ≤ 7 * q := by
  have hd := mem_closedBall_iff_norm.mp hs
  have hr : 1 / 2 ≤ s.re := by
    have h := (abs_le.mp ((Complex.abs_re_le_norm (s - 2)).trans hd)).1
    norm_num at h
    linarith
  have hn : ‖s‖ ≤ 7 / 2 := by
    have h := norm_le_norm_sub_add s 2
    rw [Complex.norm_ofNat] at h
    linarith
  have hp : 0 < s.re := by linarith
  refine (norm_LFunction_le_of_re_pos hχ hp).trans ?_
  have hdiv : (q : ℝ) / s.re ≤ 2 * q := by
    apply (div_le_iff₀ hp).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) q)]
  calc
    _ ≤ (7 / 2 : ℝ) * (2 * q) := mul_le_mul hn hdiv (by positivity) (by norm_num)
    _ = 7 * (q : ℝ) := by ring

/-- At `s = 1`, split at `q`: counting terms before `q` gives `log q`, and
cancellation of complete periods bounds the remaining integral by `1`. -/
theorem norm_LFunction_one_le_log {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ‖χ.LFunction 1‖ ≤ Real.log q + 1 := by
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (NeZero.one_le (n := q))
  have hq' : 0 < (q : ℝ) := zero_lt_one.trans_le hq
  let f (t : ℝ) : ℂ := charSum χ ⌊t⌋₊ * (t : ℂ) ^ (-((1 : ℂ) + 1))
  have hL : χ.LFunction 1 = ∫ t in Set.Ioi (1 : ℝ), f t := by
    simpa only [one_mul, f] using LFunction_eq_charSum_integral hχ (s := 1) (by simp)
  have htail : ‖∫ t in Set.Ioi (q : ℝ), f t‖ ≤ 1 := by
    simpa [f, Real.rpow_neg_one, hq'.ne'] using norm_charSum_integral_tail_le hχ (s := 1) (by simp) hq'
  have hhead : ‖∫ t in (1 : ℝ)..q, f t‖ ≤ Real.log q := calc
    _ ≤ ∫ t in (1 : ℝ)..q, t⁻¹ := by
      apply intervalIntegral.norm_integral_le_of_norm_le hq (.of_forall fun t ht ↦ ?_)
        (intervalIntegrable_inv_iff.mpr (.inr (Set.notMem_uIcc_of_lt zero_lt_one hq')))
      have ht' : 0 < t := zero_lt_one.trans ht.1
      have hA := (norm_charSum_le_length χ ⌊t⌋₊).trans (Nat.floor_le ht'.le)
      dsimp only [f]
      rw [norm_charSum_mul_cpow χ 1 ht', Complex.one_re]
      calc
        _ ≤ t * t ^ (-(1 + 1 : ℝ)) := mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg ht'.le _)
        _ = t⁻¹ := by
          conv_lhs => lhs; rw [← Real.rpow_one t]
          rw [← Real.rpow_add ht', show (1 : ℝ) + -(1 + 1) = -1 by ring, Real.rpow_neg_one]
    _ = Real.log q := by rw [integral_inv_of_pos zero_lt_one hq', div_one]
  rw [hL, ← intervalIntegral.integral_interval_add_Ioi
    (integrableOn_charSum_mul_cpow hχ (s := 1) (by simp) zero_lt_one)
    (integrableOn_charSum_mul_cpow hχ (s := 1) (by simp) hq')]
  exact (norm_add_le _ _).trans (add_le_add hhead htail)

/-- Power-form bound at `1`, with a constant depending only on `ε`. -/
theorem norm_LFunction_one_le_rpow {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {ε : ℝ} (hε : 0 < ε) : ‖χ.LFunction 1‖ ≤ (1 + ε⁻¹) * (q : ℝ) ^ ε := by
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (NeZero.one_le (n := q))
  calc
    _ ≤ Real.log q + 1 := norm_LFunction_one_le_log hχ
    _ ≤ (q : ℝ) ^ ε / ε + (q : ℝ) ^ ε :=
      add_le_add (Real.log_natCast_le_rpow_div q hε) (Real.one_le_rpow hq hε.le)
    _ = _ := by ring

/-- The circle does not meet the pole at `1`, so a single absolute constant
bounds the Riemann zeta function on it. -/
theorem exists_riemannZeta_bound_on_sphere :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Metric.sphere (2 : ℂ) (3 / 2), ‖riemannZeta s‖ ≤ C := by
  have hcont : ContinuousOn riemannZeta (Metric.sphere (2 : ℂ) (3 / 2)) := by
    intro s hs
    apply (differentiableAt_riemannZeta ?_).continuousAt.continuousWithinAt
    rintro rfl
    have h := mem_sphere_iff_norm.mp hs
    norm_num at h
  obtain ⟨C, hC⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn hcont
  exact ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), fun s hs ↦ (hC s hs).trans (le_max_right _ _)⟩

end SiegelDisk
