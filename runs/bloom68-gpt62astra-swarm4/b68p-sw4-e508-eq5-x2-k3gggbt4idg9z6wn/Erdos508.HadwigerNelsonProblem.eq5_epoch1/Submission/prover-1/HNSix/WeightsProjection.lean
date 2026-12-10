import Submission.HNSix.WeightsKoopman
import Submission.HNSix.Spherical

/-! Projection onto the continuous translation vectors. The singular remainder
of a rotation-invariant indicator has radial coefficient. The projection is
positive because the negative part of a continuous vector is continuous. -/
noncomputable section
namespace HNSix.Weights
open MeasureTheory Filter
local notation "⟪" x "," y "⟫" => inner ℝ x y
section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (π : TrRep ℂ E)

local instance : CompleteSpace π.contSubmodule :=
  π.isClosed_contSubmodule.isComplete.completeSpace_coe

def project : E →L[ℝ] E := π.contSubmodule.starProjection

theorem project_cont (v : E) : Continuous (fun t => π.U t (project π v)) :=
  π.contSubmodule.starProjection_apply_mem v

theorem project_sing (v : E) : π.Sing (v - project π v) :=
  fun w hw => π.contSubmodule.sub_starProjection_mem_orthogonal v w hw

theorem project_eq_self {v : E} (hv : Continuous (fun t => π.U t v)) : project π v = v :=
  Submodule.starProjection_eq_self_iff.mpr hv

/-- A rotation fixing `v` fixes its projection: the rotated candidate still
lies in the subspace and attains the same minimum distance to `v`. -/
theorem project_fixed (R : E ≃ₗᵢ[ℝ] E) {u : ℂ} (hu : u ≠ 0)
    (hc : ∀ t w, R (π.U t w) = π.U (u*t) (R w)) {v : E} (hv : R v = v) :
    R (project π v) = project π v := by
  have hm : R (project π v) ∈ π.contSubmodule := by
    have h (t : ℂ) : π.U t (R (project π v)) = R (π.U (t/u) (project π v)) := by
      rw [hc, mul_div_cancel₀ _ hu]
    change Continuous (fun t => π.U t (R (project π v)))
    simp_rw [h]
    exact R.continuous.comp ((project_cont π v).comp (continuous_id.div_const u))
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hm
  apply (π.contSubmodule.norm_eq_iInf_iff_inner_eq_zero hm).mp
  rw [← Submodule.starProjection_minimal (U := π.contSubmodule)]
  calc ‖v - R (project π v)‖ = ‖R (v - project π v)‖ := by rw [map_sub,hv]
       _ = _ := R.norm_map _

/-- Removing the singular component does not change any off-diagonal pairing
when its coefficient is radial. Both mixed terms vanish by orbit continuity. -/
theorem project_inner_orbits (v : E) (x y : ℂ) (hxy : y ≠ x)
    (hrad : Spherical.Radial (Spherical.coeff π (v - project π v))) :
    ⟪π.U x (project π v),π.U y (project π v)⟫ = ⟪π.U x v,π.U y v⟫ := by
  let q := project π v
  let s := v - q
  have hs : π.Sing s := project_sing π v
  have hq (a : ℂ) : Continuous (fun t => π.U t (π.U a q)) := by
    simp_rw [← π.add]
    exact (project_cont π v).comp (continuous_id.add continuous_const)
  have mix (a b : ℂ) : ⟪π.U a q,π.U b s⟫ = 0 := by
    rw [π.inner_orbits, ← neg_sub a b, ← π.move_inner]
    exact hs _ (hq _)
  have rev : ⟪π.U x s,π.U y q⟫ = 0 := (real_inner_comm _ _).trans (mix y x)
  have off : ⟪π.U x s,π.U y s⟫ = 0 := by
    rw [π.inner_orbits]
    exact π.radial_sing_eq_zero hs hrad (sub_ne_zero.mpr hxy)
  have hv : q + s = v := by dsimp [s]; abel
  calc _ = ⟪π.U x (q+s),π.U y (q+s)⟫ := by
         change ⟪π.U x q,π.U y q⟫ = _
         simp only [map_add,inner_add_left,inner_add_right,mix,rev,off,add_zero]
       _ = _ := by rw [hv]
end Hilbert

variable {μ : Measure ProperColoring}
variable (ht : ∀ a : ℂ, MeasurePreserving (ProperColoring.translate a) μ μ)

theorem project_nonneg (v : ColorL2 μ) (hv : ∀ᵐ ω ∂μ, 0 ≤ v ω) :
    ∀ᵐ ω ∂μ, 0 ≤ project (rep ht) v ω := by
  let q := project (rep ht) v
  have hc : Continuous (fun t => (rep ht).U t (Lp.negPart q)) := by
    simp_rw [translate_negPart]
    exact Lp.continuous_negPart.comp (project_cont (rep ht) v)
  have ho : ⟪Lp.negPart q,v-q⟫ = 0 := project_sing (rep ht) v _ hc
  have hle : ⟪Lp.negPart q,Lp.negPart q⟫ ≤ ⟪Lp.negPart q,v-q⟫ := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_mono_ae (L2.integrable_inner ..) (L2.integrable_inner ..)
    filter_upwards [hv, Lp.coeFn_negPart_eq_max q, Lp.coeFn_sub v q] with ω h hN hS
    simp only [Real.inner_apply,hN,hS,Pi.sub_apply]
    rcases le_total 0 (q ω) with hq|hq
    · simp [max_eq_right (neg_nonpos.mpr hq)]
    · rw [max_eq_left (neg_nonneg.mpr hq)]
      exact mul_le_mul_of_nonneg_left (by linarith) (neg_nonneg.mpr hq)
  have hz : Lp.negPart q = 0 := inner_self_eq_zero.mp (le_antisymm (hle.trans_eq ho) real_inner_self_nonneg)
  filter_upwards [Lp.coeFn_negPart_eq_max q, Lp.coeFn_zero ℝ 2 μ] with ω h h0
  rw [hz,h0] at h
  have := le_max_left (-q ω) 0
  change 0 = max (-q ω) 0 at h
  change 0 ≤ q ω
  linarith

variable [IsProbabilityMeasure μ]

/-- The coefficient of the translation-singular part of a color indicator is
radial. Equal nonzero norm displacements differ by the multiplier `w / z`. -/
theorem color_sing_radial
    (hr : ∀ (u : ℂ) (hu : ‖u‖ = 1), MeasurePreserving (ProperColoring.rotate u hu) μ μ)
    (i : Hue) : Spherical.Radial (Spherical.coeff (rep ht) (colorVec i - project (rep ht) (colorVec i))) := by
  let π := rep ht
  let f : ColorL2 μ := colorVec i
  let s := f - project π f
  intro z w hzw
  change ⟪s,π.U z s⟫ = ⟪s,π.U w s⟫
  by_cases hz : z = 0
  · have hw : w = 0 := norm_eq_zero.mp (hzw.symm.trans (hz ▸ norm_zero))
    rw [hz,hw]
  have hu : ‖w/z‖ = 1 := by rw [norm_div, ← hzw, div_self (norm_ne_zero_iff.mpr hz)]
  let R := pull (ProperColoring.rotate (w/z) hu) (hr _ hu)
  have hcov := rotate_translate ht (hr _ hu)
  have hRf : R f = f := rotate_colorVec (hr _ hu) i
  have hunit : w/z ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have hRq := project_fixed π R hunit hcov hRf
  have hRs : R s = s := by dsimp only [s]; rw [map_sub,hRf,hRq]
  have H := R.inner_map_map s (π.U z s)
  change ⟪R s,R ((rep ht).U z s)⟫ = _ at H
  rw [hRs,show R ((rep ht).U z s) = (rep ht).U ((w/z)*z) (R s) from hcov z s,
    hRs,div_mul_cancel₀ _ hz] at H
  exact H.symm

theorem sum_project_translate (z : ℂ) :
    (∑ i, (rep ht).U z (project (rep ht) (colorVec i))) = Lp.const 2 μ (1 : ℝ) := by
  have hc : Continuous (fun t => (rep ht).U t (Lp.const 2 μ (1 : ℝ))) := by
    simp_rw [translate_one]; exact continuous_const
  rw [← map_sum, ← map_sum,sum_colorVec,project_eq_self _ hc,translate_one]

end HNSix.Weights
