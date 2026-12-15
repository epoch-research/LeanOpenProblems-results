import Submission.GPY.ZetaLogDerivative
import Submission.GPY.FixedZeroFree

/-!
# The pole-removed zeta function at bounded height

The pole-removed zeta function is nonzero on the 1-line.  Compactness gives a
fixed zero-free strip at bounded height and a bound for its logarithmic
derivative.  This is paired with the quantitative large-height estimate in
`GPY.ZetaLogDerivative`.
-/

open Complex Real Set Filter
open scoped Topology
set_option maxHeartbeats 8000000
namespace GPY.ZetaLowHeight
open GPY.PrincipalContour GPY.ZetaLogDerivative GPY.FixedZeroFree GPY.ContourShift

/-- The entire pole-removed zeta function does not vanish for `Re s ≥ 1`,
including at the pole itself. -/
theorem zetaRegularized_ne_zero_of_one_le_re (s : ℂ) (hs : 1 ≤ s.re) :
    zetaRegularized s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst s
    exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
  · rw [zetaRegularized_eq_mul s hs1]
    exact mul_ne_zero (sub_ne_zero.mpr hs1) (riemannZeta_ne_zero_of_one_le_re hs)

/-- A fixed zero-free strip and logarithmic-derivative bound for the
pole-removed zeta function at heights at most two. -/
theorem exists_low_height_zeta_control :
    ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧ ∀ s : ℂ,
      1 - d ≤ s.re → s.re ≤ 3 / 2 → |s.im| ≤ 2 →
      zetaRegularized s ≠ 0 ∧ ‖zetaRegularizedLogDeriv s‖ ≤ C := by
  let Z : Set ℂ := {s | zetaRegularized s = 0}
  have hclosed : IsClosed Z := by
    change IsClosed (zetaRegularized ⁻¹' ({0} : Set ℂ))
    exact isClosed_singleton.preimage (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).continuous
  have hdisj : Disjoint (lineSegment 2) Z := by
    apply Set.disjoint_left.mpr
    intro s hs hz
    have hre := lineSegment_re hs
    exact (zetaRegularized_ne_zero_of_one_le_re s (by linarith)) hz
  obtain ⟨r, hr, hsep⟩ := Metric.exists_pos_forall_lt_edist (lineSegment_compact 2) hclosed hdisj
  let d : ℝ := (r : ℝ) / 2
  have hrR : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  have hd : 0 < d := by dsimp [d]; linarith
  have hstrip : ∀ s : ℂ, 1 - d ≤ s.re → |s.im| ≤ 2 → zetaRegularized s ≠ 0 := by
    intro s hs ht
    by_cases hright : 1 ≤ s.re
    · exact zetaRegularized_ne_zero_of_one_le_re s hright
    · intro hz
      let z : ℂ := 1 + (s.im : ℂ) * Complex.I
      have hzline : z ∈ lineSegment 2 := by
        refine ⟨s.im, abs_le.mp ht, rfl⟩
      have hsZ : s ∈ Z := hz
      have hsep' := hsep z hzline s hsZ
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hsep'
      have hdist : (r : ℝ) < dist z s :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg r)).mp hsep'
      have hdiff : z - s = ((1 - s.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [z]
      have hdist' : dist z s = 1 - s.re := by
        rw [Complex.dist_eq, hdiff, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith)]
      rw [hdist'] at hdist
      dsimp [d] at hs
      linarith
  let S : Set ℂ := contourRectangle (1 - d) (3 / 2) 2
  have hcompact : IsCompact S := by
    dsimp [S, contourRectangle]
    exact IsCompact.reProdIm isCompact_Icc isCompact_Icc
  have hzero : ∀ s ∈ S, zetaRegularized s ≠ 0 := by
    intro s hs
    have hs' := Complex.mem_reProdIm.mp hs
    have hre : 1 - d ≤ s.re := hs'.1.1
    have him : |s.im| ≤ 2 := abs_le.mpr hs'.2
    exact hstrip s hre him
  have hcont : ContinuousOn zetaRegularizedLogDeriv S :=
    (differentiableOn_zetaRegularizedLogDeriv S hzero).continuousOn
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn hcont
  refine ⟨d, |B| + 1, hd, by positivity, ?_⟩
  intro s hre hre' him
  have hs : s ∈ S := by
    apply Complex.mem_reProdIm.mpr
    exact ⟨⟨hre, hre'⟩, abs_le.mp him⟩
  exact ⟨hzero s hs, (hB s hs).trans (by have := le_abs_self B; linarith)⟩

#print axioms zetaRegularized_ne_zero_of_one_le_re
#print axioms exists_low_height_zeta_control
end GPY.ZetaLowHeight
