import Submission.Maynard.SmoothIntegration

/-!
# A smooth Maynard variational witness

The explicit step witness has a certified score at least `13328/3175`.
By smoothing its finite jump faces and applying dominated convergence to
both the mass and all coordinate slices, every strictly smaller score is
attained by a globally `C∞`, compactly supported function whose support is
contained in the unit simplex.  In particular there is such a witness with
score greater than `41/10 > 4`.

This settles the regularity issue for the variational witness.  It does not
assert the arithmetic Maynard moment asymptotics or any prime-gap theorem.
-/

open Filter Finset Set MeasureTheory
open scoped Topology BigOperators ENNReal

namespace Maynard.SmoothWitness

open Maynard.VariationalStep Maynard.SimplexTest Maynard.SimplexScale
open Maynard.PiecewiseTest Maynard.SmoothProfile Maynard.SmoothSimplex
open Maynard.SmoothIntegration

/-- The closed standard simplex in any finite dimension. -/
theorem closed_simplex (k : ℕ) : IsClosed (simplex k) := by
  have hc : IsClosed {x : Fin k → ℝ | ∀ i, 0 ≤ x i} := by
    simpa only [Set.iInter_setOf] using
      (isClosed_iInter (fun i : Fin k =>
        isClosed_le (continuous_const : Continuous (fun _ : Fin k → ℝ => (0 : ℝ)))
          (continuous_apply i)))
  have hs : IsClosed {x : Fin k → ℝ | (∑ i, x i) ≤ 1} := by
    apply isClosed_le
    · exact continuous_finsetSum Finset.univ (fun i hi => continuous_apply i)
    · exact continuous_const
  exact hc.inter hs

/-- Even the topological support lies inside the closed unit simplex. -/
theorem tsupport_smoothF_subset_simplex {k : ℕ} (hk : 0 < k) (n : ℕ) :
    tsupport (smoothF n k) ⊆ simplex k :=
  closure_minimal (support_smoothF_subset_simplex hk n) (closed_simplex k)

/-- The smooth approximants have compact support. -/
theorem smoothF_hasCompactSupport {k : ℕ} (hk : 0 < k) (n : ℕ) :
    HasCompactSupport (smoothF n k) := by
  change IsCompact (tsupport (smoothF n k))
  exact (compact_cube k).of_isClosed_subset (isClosed_tsupport _)
    ((tsupport_smoothF_subset_simplex hk n).trans (simplex_subset_cube k))

/-- The original explicit step certificate, expressed with the unit-cube
functionals. -/
theorem step_score_lower :
    (13328 / 3175 : ℝ) ≤
      (∑ i : Fin 10000, unitSliceJ 9999 (F 10000) i) / unitMass 10000 (F 10000) := by
  have hi : unitMass 10000 (F 10000) = mass 10000 :=
    (mass_eq_integral_cube (k := 10000) (by norm_num)).symm
  have hj (i : Fin 10000) : unitSliceJ 9999 (F 10000) i = JAt 9999 i :=
    (JAt_eq_integral_cube 9999 i).symm
  simp_rw [hi, hj]
  exact explicit_scaled_score_lower

theorem step_mass_pos : 0 < unitMass 10000 (F 10000) := by
  rw [show unitMass 10000 (F 10000) = mass 10000 from
    (mass_eq_integral_cube (k := 10000) (by norm_num)).symm]
  exact mass_pos (by norm_num)

theorem step_slice_pos (i : Fin 10000) : 0 < unitSliceJ 9999 (F 10000) i := by
  rw [show unitSliceJ 9999 (F 10000) i = JAt 9999 i from
    (JAt_eq_integral_cube 9999 i).symm]
  exact explicit_JAt_pos i

/-- The sum of all 10,000 smooth slice functionals converges to the sum for
the step witness. -/
theorem tendsto_sum_slices :
    Tendsto (fun n : ℕ => ∑ i : Fin 10000, unitSliceJ 9999 (smoothF n 10000) i)
      atTop (𝓝 (∑ i : Fin 10000, unitSliceJ 9999 (F 10000) i)) := by
  exact tendsto_finset_sum Finset.univ (fun i hi => tendsto_unitSliceJ_smooth 9999 i)

/-- Every score strictly below the rational lower bound is eventually
achieved, with positive denominator and all positive slices. -/
theorem eventually_smooth_score_gt {a : ℝ} (ha : a < 13328 / 3175) :
    ∀ᶠ n : ℕ in atTop,
      0 < unitMass 10000 (smoothF n 10000) ∧
      (∀ i : Fin 10000, 0 < unitSliceJ 9999 (smoothF n 10000) i) ∧
      a < (∑ i : Fin 10000, unitSliceJ 9999 (smoothF n 10000) i) /
        unitMass 10000 (smoothF n 10000) := by
  have hm := tendsto_unitMass_smooth (k := 10000) (by norm_num)
  have hmass := hm.eventually_const_lt step_mass_pos
  have hslice : ∀ᶠ n : ℕ in atTop, ∀ i : Fin 10000,
      0 < unitSliceJ 9999 (smoothF n 10000) i := by
    apply Filter.eventually_all.mpr
    intro i
    exact (tendsto_unitSliceJ_smooth 9999 i).eventually_const_lt (step_slice_pos i)
  have hstep : a * unitMass 10000 (F 10000) <
      ∑ i : Fin 10000, unitSliceJ 9999 (F 10000) i :=
    (lt_div_iff₀ step_mass_pos).mp (ha.trans_le step_score_lower)
  have hmargin := (hm.const_mul a).eventually_lt tendsto_sum_slices hstep
  filter_upwards [hmass, hslice, hmargin] with n hm' hs' hmargin'
  exact ⟨hm', hs', (lt_div_iff₀ hm').mpr hmargin'⟩

/-- A smooth compactly supported unit-simplex witness exists for every score
strictly below the certified rational bound. -/
theorem exists_smooth_unit_simplex_witness {a : ℝ} (ha : a < 13328 / 3175) :
    ∃ f : (Fin 10000 → ℝ) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ simplex 10000 ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      0 < unitMass 10000 f ∧
      (∀ i : Fin 10000, 0 < unitSliceJ 9999 f i) ∧
      a < (∑ i : Fin 10000, unitSliceJ 9999 f i) / unitMass 10000 f := by
  obtain ⟨n, hn⟩ := (eventually_smooth_score_gt ha).exists
  refine ⟨smoothF n 10000, smoothF_contDiff n 10000 (⊤ : ℕ∞),
    smoothF_hasCompactSupport (by norm_num) n,
    tsupport_smoothF_subset_simplex (by norm_num) n, ?_, hn.1, hn.2.1, hn.2.2⟩
  intro x
  exact ⟨(smoothF_bounds n 10000 x).1, smoothF_le_one n 10000 x⟩

/-- Concrete strict score above four, with global smoothness and compact
simplex support. -/
theorem exists_smooth_score_gt_four :
    ∃ f : (Fin 10000 → ℝ) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ simplex 10000 ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      0 < unitMass 10000 f ∧
      (∀ i : Fin 10000, 0 < unitSliceJ 9999 f i) ∧
      (41 / 10 : ℝ) <
        (∑ i : Fin 10000, unitSliceJ 9999 f i) / unitMass 10000 f :=
  exists_smooth_unit_simplex_witness (by norm_num)

#print axioms closed_simplex
#print axioms tsupport_smoothF_subset_simplex
#print axioms smoothF_hasCompactSupport
#print axioms step_score_lower
#print axioms tendsto_sum_slices
#print axioms eventually_smooth_score_gt
#print axioms exists_smooth_unit_simplex_witness
#print axioms exists_smooth_score_gt_four

end Maynard.SmoothWitness
