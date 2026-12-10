import Submission.E101.Stationary.StableTest

/-!
# Finite mixtures and the Følner boundary estimate

The normalizing factor is the reciprocal of the number of terms, not a
normalization of each test integral. Only nonempty windows will be used for
probability averages.
-/

namespace E101.Stationary

open MeasureTheory Topology TopologicalSpace Filter Function
open scoped ENNReal symmDiff Pointwise

variable {G Z W : Type*} [MeasurableSpace Z]

/-- Equal-weight finite mixture of measures. -/
noncomputable def finsetLawAverage (S : Finset G) (r : G → Measure Z) : Measure Z :=
  (S.card : ℝ≥0∞)⁻¹ • ∑ g ∈ S, r g

theorem map_finsetLawAverage [MeasurableSpace W] (S : Finset G) (r : G → Measure Z)
    {f : Z → W} (hf : Measurable f) :
    (finsetLawAverage S r).map f = finsetLawAverage S (fun g ↦ (r g).map f) := by
  simp only [finsetLawAverage, ← Measure.mapₗ_apply_of_measurable hf, map_smul, map_sum]

theorem finsetLawAverage_const (S : Finset G) (hS : S.Nonempty) (r : Measure Z) :
    finsetLawAverage S (fun _ ↦ r) = r := by
  rw [finsetLawAverage, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
    ENNReal.inv_mul_cancel (by exact_mod_cast hS.card_pos.ne') (by finiteness), one_smul]

/-- Integration commutes with a finite mixture when the individual integrals exist. -/
theorem integral_finsetLawAverage (S : Finset G) (r : G → Measure Z) {f : Z → ℝ}
    (hf : ∀ g ∈ S, Integrable f (r g)) :
    ∫ z, f z ∂finsetLawAverage S r = (S.card : ℝ)⁻¹ * ∑ g ∈ S, ∫ z, f z ∂r g := by
  rw [finsetLawAverage, integral_smul_measure, integral_finsetSum_measure hf]
  simp

/-- In a difference of finite sums the common terms cancel. This estimate is
independent of the summand except for its uniform bound. -/
theorem norm_sub_sum_le_symmDiff [DecidableEq G] (S U : Finset G) (w : G → ℝ) {M : ℝ}
    (hw : ∀ g, ‖w g‖ ≤ M) :
    ‖(∑ g ∈ S, w g) - ∑ g ∈ U, w g‖ ≤ ((S ∆ U).card : ℝ) * M := by
  have hc : (S ∆ U).card = (S \ U).card + (U \ S).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have hb (V : Finset G) : ‖∑ g ∈ V, w g‖ ≤ (V.card : ℝ) * M := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (s := V) fun g _ ↦ hw g
  have heq : (∑ g ∈ S, w g) - ∑ g ∈ U, w g = (∑ g ∈ S \ U, w g) - ∑ g ∈ U \ S, w g := by
    rw [← Finset.sum_inter_add_sum_sdiff S U w, ← Finset.sum_inter_add_sum_sdiff U S w,
      Finset.inter_comm U S]
    abel
  rw [heq, hc, Nat.cast_add, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hb _) (hb _))

variable {X K : Type*} [MeasurableSpace X] [TopologicalSpace K] [CompactSpace K]
  [MetrizableSpace K] [MeasurableSpace K] [BorelSpace K] {μ : Measure X} {F : X → C(K, ℝ)}

/-- Bound for one orbit term which works even for integrable unbounded tests. -/
theorem norm_stableIntegral_le {p : Measure (X × K)} (hp : p.fst = μ) (hF : Integrable F μ) :
    ‖stableIntegral p F‖ ≤ ∫ x, ‖F x‖ ∂μ := by
  simpa [dist_eq_norm, stableIntegral] using dist_stableIntegral_le hF
    (integrable_zero X C(K, ℝ) μ) hp

/-- Bound for translating the averaging window. The error is boundary/volume
multiplied by the *base* `L¹` norm; `F` itself need not be bounded. -/
theorem norm_translateAverage_sub_le [Group G] [DecidableEq G] (S : Finset G) (g : G)
    (r : G → Measure (X × K)) (hr : ∀ k, (r k).fst = μ) (hF : Integrable F μ) :
    ‖stableIntegral (finsetLawAverage S (fun k ↦ r (g * k))) F -
        stableIntegral (finsetLawAverage S r) F‖ ≤
      ((((g • S) ∆ S).card : ℝ) / S.card) * ∫ x, ‖F x‖ ∂μ := by
  let w (k : G) := stableIntegral (r k) F
  have ha : stableIntegral (finsetLawAverage S (fun k ↦ r (g * k))) F =
      (S.card : ℝ)⁻¹ * ∑ k ∈ g • S, w k := by
    simp only [Finset.smul_finset_def, smul_eq_mul, Finset.sum_image (mul_right_injective g).injOn]
    exact integral_finsetLawAverage _ _ fun k _ ↦ integrable_eval_of_fst hF (hr (g * k))
  have hb : stableIntegral (finsetLawAverage S r) F = (S.card : ℝ)⁻¹ * ∑ k ∈ S, w k :=
    integral_finsetLawAverage _ _ fun k _ ↦ integrable_eval_of_fst hF (hr k)
  rw [ha, hb, ← mul_sub, norm_mul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_sub_sum_le_symmDiff (g • S) S w
    (fun k ↦ norm_stableIntegral_le (hr k) hF)) (by positivity : 0 ≤ (S.card : ℝ)⁻¹)).trans_eq ?_
  ring

end E101.Stationary
