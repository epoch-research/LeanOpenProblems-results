import Submission.GPY.PositiveEllLocal

/-!
# The zero-gap reduction needs only positive smoothing parameter

GPY's parameter selection has `ell > 0`, so none of the local hypotheses
need cover the nonsmooth boundary case `ell = 0`.  This file proves the
resulting strictly weaker conditional reduction.  The small-conductor
Siegel–Walfisz and positive-ell logarithmic local evaluations remain explicit
unproved hypotheses, not axioms.
-/

open Filter Real Set Finset
open scoped Topology BigOperators
namespace GPY.PositiveEllReduction
open GPY.Bridge GPY.Detector GPY.MomentComponents GPY.Parameters GPY.ScaleBounds
open GPY.MassRemainder GPY.PrimeAggregation GPY.LocalReduction GPY.PositiveEllLocal
open GPY.MassAsymptoticReduction GPY.PrimeAsymptoticReduction GPY.BVQuantitative

/-- The exact moment formula at one fixed parameter choice, obtained from
the three corresponding component limits. -/
theorem averaged_moment_of_three_limits (eta δ : ℝ) (heta : 0 < eta)
    (hδq : δ < 1 / 4) (k ell : ℕ)
    (hmass : Tendsto (fun X : ℕ =>
      mass X (window eta X) (level δ X) k ell /
        baseScale X (window eta X) (level δ X) k ell) atTop (𝓝 1))
    (hinside : Tendsto (fun X : ℕ =>
      inside X (window eta X) (level δ X) k ell /
        (baseScale X (window eta X) (level δ X) k ell * Real.log (level δ X : ℝ)))
      atTop (𝓝 (coefficient k ell)))
    (houtside : Tendsto (fun X : ℕ =>
      outside X (window eta X) (level δ X) k ell /
        (baseScale X (window eta X) (level δ X) k ell * (window eta X : ℝ)))
      atTop (𝓝 1)) :
    Tendsto (fun X : ℕ => gpyMoment X (window eta X) (level δ X) k ell /
      mainScale X (window eta X) (level δ X) k ell) atTop
      (𝓝 (eta + coefficient k ell * (1 / 4 - δ) - 1)) := by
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


/-- The GPY averaged moment formula, required only for positive `ell`. -/
def PositiveEllAveragedMomentFormula : Prop :=
  ∀ (eta : ℝ), 0 < eta → ∀ (k ell : ℕ), 0 < k → 0 < ell →
    ∀ (δ : ℝ), 0 < δ → δ < 1 / 4 →
      Tendsto (fun X : ℕ => gpyMoment X (window eta X) (level δ X) k ell /
        mainScale X (window eta X) (level δ X) k ell) atTop
        (𝓝 (eta + coefficient k ell * (1 / 4 - δ) - 1))

/-- BV and the positive-ell local moment limits imply the positive-ell
averaged detector formula. -/
theorem positive_formula_of_BV_and_local (hBV : GPYMaxBV)
    (hlocal : PositiveEllLocalMainEstimates) : PositiveEllAveragedMomentFormula := by
  intro eta heta k ell hk hell δ hδ hδq
  obtain ⟨hmass, hinside, houtside⟩ := hlocal eta heta k ell hk hell δ hδ hδq
  exact averaged_moment_of_three_limits eta δ heta hδq k ell
    (mass_limit_of_local_limit eta δ heta hδ.le hδq k ell hmass)
    (inside_limit_of_local_limit hBV eta δ heta hδ hδq k ell _ hinside)
    (outside_limit_of_local_limit hBV eta δ heta hδ hδq k ell _ houtside)

/-- Positive-ell moment estimates alone suffice to produce cofinal positive
GPY moments; the chosen coefficient genuinely tends to four. -/
theorem cofinal_positivity_of_positive_formula (hformula : PositiveEllAveragedMomentFormula)
    (eta : ℝ) (heta : 0 < eta) :
    ∀ X₀ : ℕ, ∃ X k ell : ℕ, ∃ δ : ℝ,
      X₀ ≤ X ∧ window eta X ≤ X ∧
      0 < gpyMoment X (window eta X) (level δ X) k ell := by
  obtain ⟨k, ell, δ, hk, hell, hδ, hδq, hlead⟩ := choose_parameters eta heta
  have hlim := hformula eta heta k ell hk hell δ hδ hδq
  have hratio : ∀ᶠ X : ℕ in atTop,
      0 < gpyMoment X (window eta X) (level δ X) k ell /
        mainScale X (window eta X) (level δ X) k ell :=
    hlim.eventually (Ioi_mem_nhds hlead)
  have hevent : ∀ᶠ X : ℕ in atTop,
      window eta X ≤ X ∧ 0 < gpyMoment X (window eta X) (level δ X) k ell := by
    filter_upwards [eventually_window_le eta heta,
      eventually_mainScale_pos eta δ heta hδq k ell, hratio] with X hW hscale hr
    exact ⟨hW, (div_pos_iff_of_pos_right hscale).mp hr⟩
  intro X₀
  obtain ⟨X, ⟨hW, hpos⟩, hXX⟩ := (hevent.and (eventually_ge_atTop X₀)).exists
  exact ⟨X, k, ell, δ, hXX, hW, hpos⟩

/-- The positive-ell formula gives the exact cofinal `C=0` inequality. -/
theorem small_gap_of_positive_formula (hformula : PositiveEllAveragedMomentFormula) :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, Erdos5.normalizedGap n < ε := by
  apply small_gap_of_cofinal_positive_moments
  intro eta heta X₀
  obtain ⟨X, k, ell, δ, hX, hW, hmoment⟩ :=
    cofinal_positivity_of_positive_formula hformula eta heta X₀
  refine ⟨X, window eta X, aggregateWeight (level δ X) (window eta X) k ell,
    hX, hW, ?_, ?_, hmoment⟩
  · exact Nat.floor_le (mul_nonneg heta.le (Real.log_natCast_nonneg X))
  · intro n _
    exact aggregateWeight_nonneg _ _ _ _ _

/-- Any cofinal small-gap assertion gives a strictly increasing subsequence
converging to the specified value `0`. -/
theorem zero_subsequence_of_cofinal_small_gaps
    (happrox : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, Erdos5.normalizedGap n < ε) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 0) := by
  have hcluster : MapClusterPt (0 : ℝ) atTop Erdos5.normalizedGap := by
    rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently]
    intro ε hε
    apply Filter.frequently_atTop.2
    intro N
    obtain ⟨n, hn, hg⟩ := happrox ε hε N
    refine ⟨n, hn, ?_⟩
    have hnonneg : 0 ≤ Erdos5.normalizedGap n :=
      div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hnonneg] using hg
  obtain ⟨n, hn, hlim⟩ := hcluster.tendsto_subseq
  exact ⟨n, hn, hlim⟩

/-- Conditional on small-conductor Siegel–Walfisz and the two positive-ell,
logarithmic-window local estimates, the `C=0` cofinal inequality follows. -/
theorem small_gap_of_SW_and_positive_log_local
    (hSW : GPY.SmallConductors.SmallConductorSiegelWalfisz)
    (hmass : PositiveEllLogMassEvaluation) (hprime : PositiveEllLogPrimeEvaluations) :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, Erdos5.normalizedGap n < ε :=
  small_gap_of_positive_formula (positive_formula_of_BV_and_local
    (GPY.BVStandard.gpyMaxBV_of_powerLevelEndpointBV (GPY.BVFromSW.powerBV_of_SW hSW))
    (positiveLocalMainEstimates_of_log hmass hprime))

/-- Under the same three inputs, the subsequential limit is exactly zero. -/
theorem zero_subsequence_of_SW_and_positive_log_local
    (hSW : GPY.SmallConductors.SmallConductorSiegelWalfisz)
    (hmass : PositiveEllLogMassEvaluation) (hprime : PositiveEllLogPrimeEvaluations) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 0) :=
  zero_subsequence_of_cofinal_small_gaps (small_gap_of_SW_and_positive_log_local hSW hmass hprime)

#print axioms averaged_moment_of_three_limits
#print axioms positive_formula_of_BV_and_local
#print axioms cofinal_positivity_of_positive_formula
#print axioms small_gap_of_positive_formula
#print axioms zero_subsequence_of_cofinal_small_gaps
#print axioms small_gap_of_SW_and_positive_log_local
#print axioms zero_subsequence_of_SW_and_positive_log_local
end GPY.PositiveEllReduction
