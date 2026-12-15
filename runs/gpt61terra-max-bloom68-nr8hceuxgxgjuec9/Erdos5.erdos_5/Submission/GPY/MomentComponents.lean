import Submission.GPY.Bridge

/-!
# Decomposing the missing GPY asymptotic into three concrete moments

The finite detector's moment is the sum of the prime contribution at shifts
inside the tuple, plus the contribution at shifts outside it, minus the
unweighted mass.  This file proves that identity and the elementary floor and
logarithm limits.  It states the three precise normalized moment estimates as
a *proposition hypothesis* and proves that they imply the previously stated
averaged first-moment formula, and hence the desired limit 0.

The three moment estimates themselves are NOT proved in this file.  Their
standard proofs use GPY's divisor-sum asymptotics, Bombieri–Vinogradov, and
Gallagher's singular-series average.
-/

open Finset Filter Real
open scoped BigOperators Topology

namespace GPY.MomentComponents

open GPY.Bridge GPY.Detector

/-- The unweighted GPY square mass on `(X,2X]`. -/
noncomputable def mass (X H R k ell : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc X (2 * X), aggregateWeight R H k ell n

/-- Prime-log contribution from shifts belonging to the selected tuple. -/
noncomputable def inside (X H R k ell : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc X (2 * X),
    ∑ S ∈ (Finset.Icc 1 H).powersetCard k,
      (∑ h ∈ S, theta (n + h)) * (truncated R ell S n) ^ 2

/-- Prime-log contribution from the other shifts in the window. -/
noncomputable def outside (X H R k ell : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc X (2 * X),
    ∑ S ∈ (Finset.Icc 1 H).powersetCard k,
      (∑ h ∈ Finset.Icc 1 H \ S, theta (n + h)) * (truncated R ell S n) ^ 2

/-- The three moments add up exactly to the detector's first moment. -/
theorem gpyMoment_eq_components (X H R k ell : ℕ) :
    gpyMoment X H R k ell = inside X H R k ell + outside X H R k ell -
      Real.log (3 * (X : ℝ)) * mass X H R k ell := by
  classical
  have hsplit (n : ℕ) : windowTheta n H * aggregateWeight R H k ell n =
      (∑ S ∈ (Finset.Icc 1 H).powersetCard k,
        (∑ h ∈ S, theta (n + h)) * (truncated R ell S n) ^ 2) +
      (∑ S ∈ (Finset.Icc 1 H).powersetCard k,
        (∑ h ∈ Finset.Icc 1 H \ S, theta (n + h)) * (truncated R ell S n) ^ 2) := by
    unfold windowTheta aggregateWeight
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S hS
    have hsub := (Finset.mem_powersetCard.mp hS).1
    have hs := Finset.sum_sdiff (f := fun h => theta (n + h)) hsub
    rw [← add_mul]
    congr 1
    linarith
  unfold gpyMoment firstMoment inside outside mass
  simp_rw [sub_mul, hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]

/-- The positive main mass in GPY (3.8), omitting the final `log X`. -/
noncomputable def baseScale (X H R k ell : ℕ) : ℝ :=
  (((Nat.choose (2 * ell) ell : ℝ) / ((k + 2 * ell).factorial : ℝ)) /
    (k.factorial : ℝ)) * (X : ℝ) * (H : ℝ) ^ k *
      Real.log (R : ℝ) ^ (k + 2 * ell)

theorem mainScale_eq_base_mul_log (X H R k ell : ℕ) :
    mainScale X H R k ell = baseScale X H R k ell * Real.log (X : ℝ) := rfl

/-- `floor(eta log X)/log X → eta`. -/
theorem tendsto_window_ratio (eta : ℝ) (heta : 0 < eta) :
    Tendsto (fun X : ℕ => (window eta X : ℝ) / Real.log (X : ℝ)) atTop (𝓝 eta) := by
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  simpa [window, Function.comp_def] using (tendsto_nat_floor_mul_div_atTop heta.le).comp hlog

/-- `log(3X)/log X → 1`. -/
theorem tendsto_log_three_ratio :
    Tendsto (fun X : ℕ => Real.log (3 * (X : ℝ)) / Real.log (X : ℝ)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun X : ℕ => (Real.log (X : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog
  have hlim : Tendsto (fun X : ℕ => 1 + Real.log 3 * (Real.log (X : ℝ))⁻¹)
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add (hi.const_mul (Real.log 3)))
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  have hX0 : (X : ℝ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
  have hlog0 : Real.log (X : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < X by omega)))
  rw [Real.log_mul (by norm_num) hX0]
  field_simp
  ring

/-- The sieve level is asymptotically `X^(1/4-δ)` on the logarithmic scale,
even with the natural-number floor. -/
theorem tendsto_level_log_ratio (δ : ℝ) (hδ : δ < 1 / 4) :
    Tendsto (fun X : ℕ => Real.log (level δ X : ℝ) / Real.log (X : ℝ)) atTop
      (𝓝 ((1 / 4 : ℝ) - δ)) := by
  let α : ℝ := (1 / 4 : ℝ) - δ
  have hα : 0 < α := by dsimp [α]; linarith
  have hpow : Tendsto (fun X : ℕ => (X : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hfloor : Tendsto (fun X : ℕ => (level δ X : ℝ) / (X : ℝ) ^ α) atTop (𝓝 1) := by
    simpa [level, α, Function.comp_def] using (tendsto_nat_floor_div_atTop.comp hpow)
  have hlogfloor : Tendsto (fun X : ℕ =>
      Real.log ((level δ X : ℝ) / (X : ℝ) ^ α)) atTop (𝓝 0) := by
    simpa using hfloor.log (by norm_num)
  have hlogX : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun X : ℕ =>
      Real.log ((level δ X : ℝ) / (X : ℝ) ^ α) * (Real.log (X : ℝ))⁻¹)
      atTop (𝓝 0) := by
    simpa using hlogfloor.mul (tendsto_inv_atTop_zero.comp hlogX)
  have hlim : Tendsto (fun X : ℕ => α +
      Real.log ((level δ X : ℝ) / (X : ℝ) ^ α) * (Real.log (X : ℝ))⁻¹)
      atTop (𝓝 α) := by
    simpa using (tendsto_const_nhds.add hsmall)
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 2, hpow.eventually (eventually_ge_atTop 2)] with X hX hpowX
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hlog0 : Real.log (X : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < X by omega)))
  have hR : 2 ≤ level δ X := by
    apply Nat.le_floor
    simpa [level, α] using hpowX
  have hR0 : (level δ X : ℝ) ≠ 0 := by exact_mod_cast (show level δ X ≠ 0 by omega)
  have hpow0 : (X : ℝ) ^ α ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hXpos _)
  rw [Real.log_div hR0 hpow0, Real.log_rpow hXpos]
  field_simp
  ring


/-- **Unproved analytic hypotheses**, split according to GPY (3.1), (3.2),
and (3.6)–(3.7): unweighted mass, prime shifts inside the tuple, and prime
shifts outside the tuple.  Each is a limit of an explicit finite sum. -/
def ComponentMomentEstimates : Prop :=
  ∀ (eta : ℝ), 0 < eta → ∀ (k ell : ℕ), 0 < k →
    ∀ (δ : ℝ), 0 < δ → δ < 1 / 4 →
      Tendsto (fun X : ℕ =>
        mass X (window eta X) (level δ X) k ell /
          baseScale X (window eta X) (level δ X) k ell) atTop (𝓝 1) ∧
      Tendsto (fun X : ℕ =>
        inside X (window eta X) (level δ X) k ell /
          (baseScale X (window eta X) (level δ X) k ell *
            Real.log (level δ X : ℝ))) atTop (𝓝 (GPY.Parameters.coefficient k ell)) ∧
      Tendsto (fun X : ℕ =>
        outside X (window eta X) (level δ X) k ell /
          (baseScale X (window eta X) (level δ X) k ell *
            (window eta X : ℝ))) atTop (𝓝 1)

/-- The three separate moment estimates imply the exact averaged first-moment
formula; the floored window contributes the essential positive `eta` term. -/
theorem averagedMomentFormula_of_components (hcomponents : ComponentMomentEstimates) :
    AveragedMomentFormula := by
  intro eta heta k ell hk δ hδ hδq
  obtain ⟨hmass, hinside, houtside⟩ := hcomponents eta heta k ell hk δ hδ hδq
  have hRratio := tendsto_level_log_ratio δ hδq
  have hHratio := tendsto_window_ratio eta heta
  have hlogratio := tendsto_log_three_ratio
  have hlim := (hinside.mul hRratio).add (houtside.mul hHratio) |>.sub (hmass.mul hlogratio)
  simp only [one_mul, mul_one] at hlim
  have hlogX : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hwindow : Tendsto (fun X : ℕ => eta * Real.log (X : ℝ)) atTop atTop :=
    hlogX.const_mul_atTop heta
  have hα : 0 < (1 / 4 : ℝ) - δ := by linarith
  have hlevel : Tendsto (fun X : ℕ => (X : ℝ) ^ ((1 / 4 : ℝ) - δ)) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have htarget : Tendsto (fun X : ℕ =>
      (inside X (window eta X) (level δ X) k ell /
        (baseScale X (window eta X) (level δ X) k ell * Real.log (level δ X : ℝ))) *
          (Real.log (level δ X : ℝ) / Real.log (X : ℝ)) +
      (outside X (window eta X) (level δ X) k ell /
        (baseScale X (window eta X) (level δ X) k ell * (window eta X : ℝ))) *
          ((window eta X : ℝ) / Real.log (X : ℝ)) -
      (mass X (window eta X) (level δ X) k ell /
        baseScale X (window eta X) (level δ X) k ell) *
          (Real.log (3 * (X : ℝ)) / Real.log (X : ℝ)))
      atTop (𝓝 (eta + GPY.Parameters.coefficient k ell * (1 / 4 - δ) - 1)) := by
    have hreorder : GPY.Parameters.coefficient k ell * (1 / 4 - δ) + eta - 1 =
        eta + GPY.Parameters.coefficient k ell * (1 / 4 - δ) - 1 := by ring
    rw [hreorder] at hlim
    exact hlim
  apply htarget.congr'
  filter_upwards [eventually_ge_atTop 2, hwindow.eventually (eventually_ge_atTop 1),
    hlevel.eventually (eventually_ge_atTop 2),
    eventually_mainScale_pos eta δ heta hδq k ell] with X hX hW hR hscale
  have hH : 1 ≤ window eta X := by
    apply Nat.le_floor
    simpa [window] using hW
  have hLevel : 2 ≤ level δ X := by
    apply Nat.le_floor
    simpa [level] using hR
  have hH0 : (window eta X : ℝ) ≠ 0 := by exact_mod_cast (show window eta X ≠ 0 by omega)
  have hlogX0 : Real.log (X : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < X by omega)))
  have hlogR0 : Real.log (level δ X : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < level δ X by omega)))
  have hbase0 : baseScale X (window eta X) (level δ X) k ell ≠ 0 := by
    intro hb
    rw [mainScale_eq_base_mul_log, hb, zero_mul] at hscale
    linarith
  rw [gpyMoment_eq_components, mainScale_eq_base_mul_log]
  field_simp

/-- Under the explicitly separated analytic hypotheses, cofinally small
normalized consecutive prime gaps follow. -/
theorem small_gap_of_component_estimates (hcomponents : ComponentMomentEstimates) :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, Erdos5.normalizedGap n < ε :=
  GPY.Bridge.small_gap_of_averagedMomentFormula (averagedMomentFormula_of_components hcomponents)

/-- The same hypotheses yield a subsequence converging to the explicit value
`0`, not merely an unspecified finite cluster point. -/
theorem zero_subsequence_of_component_estimates (hcomponents : ComponentMomentEstimates) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 0) :=
  GPY.Bridge.zero_subsequence_of_averagedMomentFormula (averagedMomentFormula_of_components hcomponents)

#print axioms averagedMomentFormula_of_components
#print axioms small_gap_of_component_estimates
#print axioms zero_subsequence_of_component_estimates

#print axioms gpyMoment_eq_components
#print axioms mainScale_eq_base_mul_log
#print axioms tendsto_window_ratio
#print axioms tendsto_log_three_ratio
#print axioms tendsto_level_log_ratio

end GPY.MomentComponents
