import Submission.FW16FourWeb
import Submission.FourWebMollify19

/-! # From four-web rigidity to the slope and intercept on almost every leaf -/

namespace FW16
open Set MeasureTheory E101FourWebMollify

theorem projectiveMap_eq_pair (d : PCoeff) (z : E) :
    projectiveMap d z = (px d z, py d z) := rfl

theorem ae_proj_four_web_leaf_params {Ω : Set E} (hΩ : IsOpen Ω) (cΩ : Convex ℝ Ω)
    {P Q : E → ℝ} (hP : LocallyIntegrableOn P Ω volume) (hQ : LocallyIntegrableOn Q Ω volume)
    {m : Fin 4 → ℝ} (hm : m.Injective) {U V : Fin 4 → ℝ → ℝ}
    (hprof : ∀ i, ∀ᵐ z ∂volume.restrict Ω, Q z - m i * P z =
      z.1 * U i (z.2 - m i * z.1) + V i (z.2 - m i * z.1)) :
    ∃ d : PCoeff, (∀ᵐ z ∂volume.restrict Ω, P z = px d z ∧ Q z = py d z) ∧
      ∀ i, ∀ᵐ s : ℝ ∂volume, (∃ t, point (m i) s t ∈ Ω) →
        U i s = projSlope d (m i) s ∧ V i s = projIntercept d (m i) s := by
  obtain ⟨d, hd⟩ := ae_proj_four_web hΩ cΩ hP hQ hm hprof
  refine ⟨d, hd, ?_⟩
  intro i
  apply ae_projective_leaf_params (F := fun z => (P z, Q z)) d hΩ
  · filter_upwards [(ae_restrict_iff' hΩ.measurableSet).1 hd] with z hz hzΩ
    rw [projectiveMap_eq_pair]
    exact Prod.ext (hz hzΩ).1 (hz hzΩ).2
  · exact (ae_restrict_iff' hΩ.measurableSet).1 (hprof i)

theorem ae_leaf_params_on_axis {ι : Type*} [Countable ι] {I : Set ℝ} (hI : MeasurableSet I)
    {Ω : Set E} (haxis : ∀ s ∈ I, ((0, s) : E) ∈ Ω)
    {d : PCoeff} {m : ι → ℝ} {U V : ι → ℝ → ℝ}
    (h : ∀ i, ∀ᵐ s : ℝ ∂volume, (∃ t, point (m i) s t ∈ Ω) →
      U i s = projSlope d (m i) s ∧ V i s = projIntercept d (m i) s) :
    ∀ᵐ s ∂volume.restrict I, ∀ i, U i s = projSlope d (m i) s ∧ V i s = projIntercept d (m i) s := by
  apply (ae_restrict_iff' hI).2
  filter_upwards [ae_all_iff.2 h] with s hs hsI i
  exact hs i ⟨0, by simpa [point] using haxis s hsI⟩

def webDiamond (M : ℝ) : Set E := {z | |z.2| + M * |z.1| < 1}

theorem ae_proj_four_web_diamond {M : ℝ} (hM : 0 ≤ M)
    {P Q : E → ℝ} (hP : LocallyIntegrableOn P (webDiamond M) volume)
    (hQ : LocallyIntegrableOn Q (webDiamond M) volume)
    {m : Fin 4 → ℝ} (hm : m.Injective) {U V : Fin 4 → ℝ → ℝ}
    (hprof : ∀ i, ∀ᵐ z ∂volume.restrict (webDiamond M), Q z - m i * P z =
      z.1 * U i (z.2 - m i * z.1) + V i (z.2 - m i * z.1)) :
    ∃ d : PCoeff, (∀ᵐ z ∂volume.restrict (webDiamond M), P z = px d z ∧ Q z = py d z) ∧
      ∀ᵐ s ∂volume.restrict (Ioo (-1 : ℝ) 1), ∀ i,
        U i s = projSlope d (m i) s ∧ V i s = projIntercept d (m i) s := by
  have ho : IsOpen (webDiamond M) := isOpen_lt
    (by fun_prop : Continuous fun z : E => |z.2| + M * |z.1|) continuous_const
  have habs (L : E →ₗ[ℝ] ℝ) : ConvexOn ℝ univ (fun z => |L z|) := by
    simpa [Real.norm_eq_abs, Function.comp_def] using
      (convexOn_norm (convex_univ : Convex ℝ (univ : Set ℝ))).comp_linearMap L
  have hc : Convex ℝ (webDiamond M) := by
    simpa [webDiamond, Pi.add_apply, smul_eq_mul] using
      ((habs (LinearMap.snd ℝ ℝ ℝ)).add (ConvexOn.smul hM (habs (LinearMap.fst ℝ ℝ ℝ)))).convex_lt 1
  obtain ⟨d, hd, hs⟩ := ae_proj_four_web_leaf_params ho hc hP hQ hm hprof
  refine ⟨d, hd, ae_leaf_params_on_axis measurableSet_Ioo ?_ hs⟩
  intro s hsI
  simpa [webDiamond] using (abs_lt.mpr hsI : |s| < 1)


end FW16
