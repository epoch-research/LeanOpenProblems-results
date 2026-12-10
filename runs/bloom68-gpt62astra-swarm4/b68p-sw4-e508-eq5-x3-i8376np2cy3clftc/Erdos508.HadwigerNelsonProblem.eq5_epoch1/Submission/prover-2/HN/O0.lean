import Mathlib
import Submission.HN.O0Coloring

/-! # Consequences of O0 for two-point probabilities and complex/real `L²`

Import this module for the invariant law (`exists_invariant_proper_law`) and for
its two-point laws, radial coefficient of each label, and finite Gram matrices.
-/

open Set MeasureTheory
open scoped ENNReal Topology BigOperators ComplexOrder
noncomputable section

namespace HNFormal.O0

variable {k : ℕ}

/-- An arbitrary event in the joint distribution of the two labels. -/
def twoSite (B : Set (Fin k × Fin k)) (x y : K) : Set (Coloring k) :=
  {d | (d x, d y) ∈ B}

lemma measurableSet_twoSite (B : Set (Fin k × Fin k)) (x y : K) : MeasurableSet (twoSite B x y) :=
  (B.toFinite.measurableSet).preimage ((measurable_pi_apply x).prodMk (measurable_pi_apply y))

namespace InvariantProperLaw
variable {ν : Measure (Coloring k)} (h : InvariantProperLaw ν)
include h

lemma twoSite_translate (B : Set (Fin k × Fin k)) (a x y : K) :
    ν (twoSite B (x+a) (y+a)) = ν (twoSite B x y) :=
  (h.translation a).measure_preimage (measurableSet_twoSite B x y).nullMeasurableSet

lemma twoSite_rotate (B : Set (Fin k × Fin k)) (u : K) (hu : ‖u‖ = 1) (x y : K) :
    ν (twoSite B (u*x) (u*y)) = ν (twoSite B x y) :=
  (h.rotation u hu).measure_preimage (measurableSet_twoSite B x y).nullMeasurableSet

lemma twoSite_eq_root (B : Set (Fin k × Fin k)) (x y : K) :
    ν (twoSite B x y) = ν (twoSite B 0 (y-x)) := by
  simpa using h.twoSite_translate B x 0 (y-x)

lemma twoSite_root_radial (B : Set (Fin k × Fin k)) {v w : K} (he : ‖v‖ = ‖w‖) :
    ν (twoSite B 0 v) = ν (twoSite B 0 w) := by
  by_cases hv : v = 0
  · have hw : w = 0 := norm_eq_zero.mp (by simpa [hv] using he.symm)
    simp [hv, hw]
  · have hu : ‖w / v‖ = 1 := by rw [norm_div, ← he, div_self (norm_ne_zero_iff.mpr hv)]
    simpa [div_mul_cancel₀ w hv] using (h.twoSite_rotate B (w/v) hu 0 v).symm

/-- Joint two-label probabilities depend only on the physical distance, including at radius 0. -/
lemma twoSite_radial (B : Set (Fin k × Fin k)) {x y z w : K} (he : dist x y = dist z w) :
    ν (twoSite B x y) = ν (twoSite B z w) := by
  rw [h.twoSite_eq_root B x y, h.twoSite_eq_root B z w]
  apply h.twoSite_root_radial
  rwa [← dist_eq_norm, ← dist_eq_norm, dist_comm y x, dist_comm w z]

lemma sameLabel_radial {x y z w : K} (he : dist x y = dist z w) :
    ν {d | d x = d y} = ν {d | d z = d w} := h.twoSite_radial {p | p.1 = p.2} he

lemma sameLabel_unit {x y : K} (he : dist x y = 1) : ν {d | d x = d y} = 0 := by
  simpa only [ae_iff, not_not] using h.ae_proper.mono (fun _ hd ↦ proper_iff_dist.mp hd x y he)

end InvariantProperLaw

@[simp] lemma sameLabel_self (ν : Measure (Coloring k)) [IsProbabilityMeasure ν] (x : K) :
    ν {d | d x = d x} = 1 := by simp

/-- The label `i` occurs at site `x`. -/
def labelSet (i : Fin k) (x : K) : Set (Coloring k) := {d | d x = i}

lemma measurableSet_labelSet (i : Fin k) (x : K) : MeasurableSet (labelSet i x) :=
  (measurableSet_singleton i).preimage (measurable_pi_apply x)

/-- Real two-point correlation of label `i`, based at the origin. -/
def rootCoeff (ν : Measure (Coloring k)) (i : Fin k) (v : K) : ℝ :=
  ν.real (labelSet i 0 ∩ labelSet i v)

lemma InvariantProperLaw.rootCoeff_radial {ν : Measure (Coloring k)} (h : InvariantProperLaw ν)
    (i : Fin k) {v w : K} (he : ‖v‖ = ‖w‖) : rootCoeff ν i v = rootCoeff ν i w :=
  congrArg ENNReal.toReal (h.twoSite_root_radial {p | p.1 = i ∧ p.2 = i} he)

lemma InvariantProperLaw.rootCoeff_unit {ν : Measure (Coloring k)} (h : InvariantProperLaw ν)
    (i : Fin k) {v : K} (hv : ‖v‖ = 1) : rootCoeff ν i v = 0 := by
  have hn : ν {d | d 0 = d v} = 0 := by simpa using h.unit_null 0 v hv
  have hsub : labelSet i 0 ∩ labelSet i v ⊆ {d | d 0 = d v} := fun _ hd ↦ (hd.1 : _ = i).trans hd.2.symm
  simp only [rootCoeff, measureReal_def, measure_mono_null hsub hn, ENNReal.toReal_zero]

lemma sum_rootCoeff_zero (ν : Measure (Coloring k)) [IsProbabilityMeasure ν] :
    ∑ i : Fin k, rootCoeff ν i 0 = 1 := by
  have hd : Pairwise (Function.onFun Disjoint (fun i : Fin k ↦ labelSet i 0)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun d hi hj ↦ hij ((hi : d 0 = i).symm.trans hj)
  have hU : ⋃ i : Fin k, labelSet i 0 = univ := iUnion_eq_univ_iff.mpr (fun d ↦ ⟨d 0, rfl⟩)
  simpa [rootCoeff, hU] using (measureReal_iUnion_fintype (μ := ν) hd (fun i ↦ measurableSet_labelSet i 0)).symm

section Hilbert
variable (𝕜 : Type*) [RCLike 𝕜] (ν : Measure (Coloring k)) [IsFiniteMeasure ν]

/-- The actual `L²` indicator vector for the label `i` at the site `x`. -/
def siteVector (i : Fin k) (x : K) : Lp 𝕜 2 ν :=
  indicatorConstLp 2 (measurableSet_labelSet i x) (measure_ne_top ν _) (1 : 𝕜)

lemma siteVector_ae (i : Fin k) (x : K) :
    ⇑(siteVector 𝕜 ν i x) =ᵐ[ν] fun d ↦ if d x = i then 1 else 0 :=
  (indicatorConstLp_coeFn (hs := measurableSet_labelSet i x) (hμs := measure_ne_top ν _)
    (p := 2) (c := (1 : 𝕜))).mono fun d hd ↦ by
      by_cases he : d x = i <;> simpa [siteVector, Set.indicator_apply, labelSet, he] using hd

lemma sum_siteVector (x : K) :
    ∑ i : Fin k, siteVector 𝕜 ν i x = Lp.const 2 ν (1 : 𝕜) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦ siteVector 𝕜 ν i x),
    Filter.eventually_all.mpr (fun i ↦ siteVector_ae 𝕜 ν i x), Lp.coeFn_const 2 ν (1 : 𝕜)]
    with d hsum hd hconst
  rw [hsum, hconst]
  simpa using Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ hd i)

lemma siteVector_nonneg (ν : Measure (Coloring k)) [IsFiniteMeasure ν] (i : Fin k) (x : K) :
    ∀ᵐ d ∂ν, 0 ≤ siteVector ℝ ν i x d :=
  (siteVector_ae ℝ ν i x).mono fun d hd ↦ by rw [hd]; by_cases e : d x = i <;> simp [e]

lemma siteVector_translate (h : InvariantProperLaw ν) (i : Fin k) (a x : K) :
    Lp.compMeasurePreserving (translate a) (h.translation a) (siteVector 𝕜 ν i x) =
      siteVector 𝕜 ν i (x+a) := rfl

lemma siteVector_rotate (h : InvariantProperLaw ν) (i : Fin k) (u : K) (hu : ‖u‖ = 1) (x : K) :
    Lp.compMeasurePreserving (rotate u) (h.rotation u hu) (siteVector 𝕜 ν i x) =
      siteVector 𝕜 ν i (u*x) := rfl

lemma inner_siteVector (h : InvariantProperLaw ν) (i : Fin k) (x y : K) :
    inner 𝕜 (siteVector 𝕜 ν i x) (siteVector 𝕜 ν i y) = (rootCoeff ν i (y-x) : 𝕜) := by
  rw [siteVector, siteVector, L2.inner_indicatorConstLp_one_indicatorConstLp_one]
  exact congrArg (fun t : ℝ≥0∞ ↦ (t.toReal : 𝕜)) (h.twoSite_eq_root {p | p.1 = i ∧ p.2 = i} x y)

lemma inner_siteVector_unit (h : InvariantProperLaw ν) (i : Fin k) (x y : K)
    (hxy : dist x y = 1) : inner 𝕜 (siteVector 𝕜 ν i x) (siteVector 𝕜 ν i y) = 0 := by
  have hn : ‖y-x‖ = 1 := by rwa [← dist_eq_norm, dist_comm]
  simp only [inner_siteVector 𝕜 ν h, h.rootCoeff_unit i hn, RCLike.ofReal_zero]

/-- Positive definiteness of the coefficient kernel in every finite test (in particular over `ℂ`). -/
theorem rootCoeff_posSemidef (h : InvariantProperLaw ν) {J : Type*} [Finite J]
    (i : Fin k) (v : J → K) :
    (Matrix.of fun a b : J ↦ (rootCoeff ν i (v b-v a) : 𝕜)).PosSemidef := by
  convert! Matrix.posSemidef_gram 𝕜 (fun a ↦ siteVector 𝕜 ν i (v a)) using 1
  ext a b
  exact (inner_siteVector 𝕜 ν h i (v a) (v b)).symm

end Hilbert
end HNFormal.O0
