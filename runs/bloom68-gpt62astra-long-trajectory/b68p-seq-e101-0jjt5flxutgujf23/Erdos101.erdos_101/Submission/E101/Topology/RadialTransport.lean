import Submission.E101.Topology.RadialBasic
import Mathlib.Analysis.Normed.Module.Normalize

/-! # Functorial compactification of invertible linear charts -/
namespace E101.Radial
open Metric NormedSpace Function
noncomputable section
variable {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Positive even at the sphere, since an isomorphism cannot kill a direction. -/
def denom (E : V ≃ₗ[ℝ] W) (x : Fiber V) : ℝ := height x + ‖E x.val‖

theorem denom_pos (E : V ≃ₗ[ℝ] W) (x : Fiber V) : 0 < denom E x := by
  by_cases h : x.val = 0
  · simp [denom, height, h]
  · exact add_pos_of_nonneg_of_pos (height_nonneg x) (norm_pos_iff.mpr (E.map_ne_zero_iff.mpr h))

/-- On the sphere the only normalization is by a **positive** scalar. -/
def mapDirection (E : V ≃ₗ[ℝ] W) (e : Direction V) : Direction W :=
  ⟨normalize (E e.val), mem_sphere_zero_iff_norm.mpr <|
    norm_normalize (E.map_ne_zero_iff.mpr (ne_zero_of_mem_unit_sphere e))⟩

variable [FiniteDimensional ℝ V]

/-- `x ↦ E x / (1 - ‖x‖ + ‖E x‖)` on the whole compactum. -/
def transport (E : V ≃ₗ[ℝ] W) : C(Fiber V, Fiber W) where
  toFun x := ⟨(denom E x)⁻¹ • E x.val, mem_closedBall_zero_iff.mpr <| by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (denom_pos E x)).le, ← div_eq_inv_mul,
      div_le_one (denom_pos E x)]; exact le_add_of_nonneg_left (height_nonneg x)⟩
  continuous_toFun := by
    have hc := E.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_subtype_val (p := (· ∈ closedBall (0 : V) 1)))
    exact (((continuous_height.add hc.norm).inv₀ fun x => (denom_pos E x).ne').smul hc).subtype_mk _

@[simp] theorem transport_val (E : V ≃ₗ[ℝ] W) (x : Fiber V) :
    (transport E x).val = (denom E x)⁻¹ • E x.val := rfl

@[simp] theorem transport_finite (E : V ≃ₗ[ℝ] W) (v : V) :
    transport E (finite v) = finite (E v) := by
  have hp : 0 < 1 + ‖v‖ := by positivity
  have hd : denom E (finite v) = (1 + ‖v‖)⁻¹ * (1 + ‖E v‖) := by
    rw [denom, height_finite, finite_val, map_smul, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le]
    ring
  apply Subtype.ext
  simp [hd, smul_smul, hp.ne']

@[simp] theorem transport_origin (E : V ≃ₗ[ℝ] W) : transport E (finite 0) = finite 0 := by simp

@[simp] theorem transport_boundary (E : V ≃ₗ[ℝ] W) (e : Direction V) :
    transport E (boundary e) = boundary (mapDirection E e) := by
  apply Subtype.ext; simp [denom, mapDirection, NormedSpace.normalize]

@[simp] theorem transport_refl (x : Fiber V) : transport (.refl ℝ V) x = x := by
  apply Subtype.ext; simp [denom, height]

variable [FiniteDimensional ℝ W]

/-- Composition on finite *and* infinite arguments. The dense finite chart
also shows that there is only one possible continuous extension. -/
theorem transport_trans (E : V ≃ₗ[ℝ] W) (F : W ≃ₗ[ℝ] U) (x : Fiber V) :
    transport (E.trans F) x = transport F (transport E x) := by
  apply congrFun (denseRange_finite.equalizer (transport (E.trans F)).continuous
    ((transport F).continuous.comp (transport E).continuous) ?_) x
  funext v; simp [comp_def]

/-- A compactified change of coordinates is a homeomorphism. -/
def transportEquiv (E : V ≃ₗ[ℝ] W) : Fiber V ≃ₜ Fiber W where
  toFun := transport E
  invFun := transport E.symm
  left_inv x := by rw [← transport_trans, LinearEquiv.self_trans_symm, transport_refl]
  right_inv x := by rw [← transport_trans, LinearEquiv.symm_trans_self, transport_refl]
  continuous_toFun := (transport E).continuous
  continuous_invFun := (transport E.symm).continuous

end
end E101.Radial
