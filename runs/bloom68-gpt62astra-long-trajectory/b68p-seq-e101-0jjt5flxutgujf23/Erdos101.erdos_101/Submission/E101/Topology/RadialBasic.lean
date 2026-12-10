import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Tactic

/-! # The compact radial fiber

The closed unit ball, not the one-point compactification or projective space:
its boundary remembers the **oriented** direction of escape. In finite real
dimension it inherits `CompactSpace` and `MetricSpace`; no basis, choice of a
Euclidean norm, or positive-rank assumption is required.
-/

namespace E101.Radial
open Metric Set Topology Filter
noncomputable section

abbrev Fiber (V : Type*) [NormedAddCommGroup V] := ↥(closedBall (0 : V) 1)
abbrev Direction (V : Type*) [NormedAddCommGroup V] := ↥(sphere (0 : V) 1)

variable {V : Type*} [NormedAddCommGroup V]

/-- The missing radial coordinate. Zero exactly on the sphere. -/
def height (x : Fiber V) : ℝ := 1 - ‖x.val‖

theorem norm_le_one (x : Fiber V) : ‖x.val‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property

theorem height_nonneg (x : Fiber V) : 0 ≤ height x := sub_nonneg.mpr (norm_le_one x)

@[fun_prop] theorem continuous_height : Continuous (height (V := V)) :=
  continuous_const.sub continuous_subtype_val.norm

/-- Include a unit direction, without identifying antipodes. -/
def boundary (e : Direction V) : Fiber V := ⟨e.val, sphere_subset_closedBall e.property⟩

@[simp] theorem boundary_val (e : Direction V) : (boundary e).val = e.val := rfl

@[simp] theorem height_boundary (e : Direction V) : height (boundary e) = 0 := by
  simp [height, norm_eq_of_mem_sphere e]

@[fun_prop] theorem continuous_boundary : Continuous (boundary (V := V)) :=
  continuous_subtype_val.subtype_mk _

private theorem scale_pos (v : V) : 0 < 1 + ‖v‖ := by positivity

variable [NormedSpace ℝ V]

private theorem norm_scaled (v : V) : ‖(1 + ‖v‖)⁻¹ • v‖ = ‖v‖ / (1 + ‖v‖) := by
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (scale_pos v)).le, div_eq_inv_mul]

/-- The finite chart, `v ↦ v / (1 + ‖v‖)`. -/
def finite (v : V) : Fiber V := ⟨(1 + ‖v‖)⁻¹ • v, mem_closedBall_zero_iff.mpr <| by
  rw [norm_scaled, div_le_one (scale_pos v)]; linarith⟩

@[simp] theorem finite_val (v : V) : (finite v).val = (1 + ‖v‖)⁻¹ • v := rfl

@[simp] theorem height_finite (v : V) : height (finite v) = (1 + ‖v‖)⁻¹ := by
  rw [height, finite_val, norm_scaled]; field_simp [(scale_pos v).ne']; ring

theorem height_finite_pos (v : V) : 0 < height (finite v) := by
  rw [height_finite]; exact inv_pos.mpr (scale_pos v)

@[fun_prop] theorem continuous_finite : Continuous (finite (V := V)) :=
  (((continuous_const.add continuous_norm).inv₀ fun v => (scale_pos v).ne').smul continuous_id).subtype_mk _

/-- Only a finite readback when `0 < height x`. Use `decode` to distinguish
infinity from a vector. -/
def unscale (x : Fiber V) : V := (height x)⁻¹ • x.val

@[simp] theorem unscale_finite (v : V) : unscale (finite v) = v := by
  simp [unscale, smul_smul, (scale_pos v).ne']

theorem finite_unscale {x : Fiber V} (hx : 0 < height x) : finite (unscale x) = x := by
  apply Subtype.ext
  rw [finite_val, unscale, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hx).le, smul_smul]
  suffices (1 + (height x)⁻¹ * ‖x.val‖)⁻¹ * (height x)⁻¹ = 1 by rw [this, one_smul]
  have h : height x + ‖x.val‖ = 1 := sub_add_cancel ..
  field_simp [hx.ne']; linarith

/-- The vector chart is a homeomorphism onto the relative open interior. -/
def finiteChart : V ≃ₜ {x : Fiber V // 0 < height x} where
  toFun v := ⟨finite v, height_finite_pos v⟩
  invFun x := unscale x.val
  left_inv := unscale_finite
  right_inv x := Subtype.ext (finite_unscale x.property)
  continuous_toFun := continuous_finite.subtype_mk _
  continuous_invFun := ((continuous_height.comp continuous_subtype_val).inv₀ fun x => x.property.ne').smul
    (continuous_subtype_val.comp continuous_subtype_val)

theorem isOpenEmbedding_finite : Topology.IsOpenEmbedding (finite (V := V)) :=
  (isOpen_lt continuous_const continuous_height).isOpenEmbedding_subtypeVal.comp finiteChart.isOpenEmbedding

theorem range_finite : range (finite (V := V)) = {x | 0 < height x} := by
  ext x; exact ⟨fun ⟨v, hv⟩ => hv ▸ height_finite_pos v, fun hx => ⟨_, finite_unscale hx⟩⟩

theorem denseRange_finite : DenseRange (finite (V := V)) := by
  intro x
  rw [closure_subtype, range_finite]
  have h : Subtype.val '' {y : Fiber V | 0 < height y} = ball (0 : V) 1 := by
    ext v
    simp only [mem_image, mem_ofPred_eq, mem_ball_zero_iff]
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ sub_pos.mp hy,
      fun hv => ⟨⟨v, mem_closedBall_zero_iff.mpr hv.le⟩, sub_pos.mpr hv, rfl⟩⟩
  rw [h, closure_ball _ one_ne_zero]; exact x.property

/-- Approaching any oriented infinity forces inverse height to diverge. -/
theorem inv_height_escape {ι : Type*} {l : Filter ι} {v : ι → V} {e : Direction V}
    (h : Tendsto (fun i => finite (v i)) l (𝓝 (boundary e))) :
    Tendsto (fun i => (height (finite (v i)))⁻¹) l atTop := by
  apply Tendsto.inv_tendsto_nhdsGT_zero
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun i => height_finite_pos _⟩
  simpa only [Function.comp_def, height_boundary] using (continuous_height.tendsto _).comp h

theorem tendsto_norm_of_finite_boundary {ι : Type*} {l : Filter ι} {v : ι → V} {e : Direction V}
    (h : Tendsto (fun i => finite (v i)) l (𝓝 (boundary e))) : Tendsto (fun i => ‖v i‖) l atTop := by
  have ht := inv_height_escape h
  simp only [height_finite, inv_inv] at ht
  apply Filter.tendsto_atTop.mpr; intro a
  filter_upwards [ht.eventually_ge_atTop (1+a)] with i hi
  exact le_of_add_le_add_left hi

/-- The coproduct is for **Borel** decoding, not a disjoint-union topology on the ball. -/
def decode (x : Fiber V) : V ⊕ Direction V :=
  if h : 0 < height x then .inl (unscale x) else
    .inr ⟨x.val, mem_sphere_zero_iff_norm.mpr <| le_antisymm (norm_le_one x) (by
      have := not_lt.mp h; unfold height at this; linarith)⟩

@[simp] theorem decode_finite (v : V) : decode (finite v) = .inl v := by
  rw [decode, dif_pos (height_finite_pos v), unscale_finite]

@[simp] theorem decode_boundary (e : Direction V) : decode (boundary e) = .inr e := by
  simp [decode]

/-- Exhaustion of the *entire* closed ball, including in dimension zero. -/
theorem finite_or_boundary (x : Fiber V) : (∃ v, finite v = x) ∨ (∃ e, boundary e = x) := by
  by_cases h : 0 < height x
  · exact .inl ⟨_, finite_unscale h⟩
  · refine .inr ⟨⟨x.val, mem_sphere_zero_iff_norm.mpr ?_⟩, rfl⟩
    exact le_antisymm (norm_le_one x) (by simpa [height, not_lt] using h)

instance : Nonempty (Fiber V) := ⟨finite (0 : V)⟩

section Borel
variable [MeasurableSpace V] [BorelSpace V]

theorem measurable_decode : Measurable (decode (V := V)) := by
  let s := {x : Fiber V | 0 < height x}
  have hs : MeasurableSet s := (isOpen_lt continuous_const continuous_height).measurableSet
  apply measurable_of_restrict_of_restrict_compl hs
  · have h : s.domRestrict decode = fun x : s => Sum.inl (unscale x.val) := by
      funext x; exact dif_pos x.property
    rw [h]; exact measurable_inl.comp finiteChart.symm.continuous.measurable
  · let e (x : (sᶜ : Set (Fiber V))) : Direction V := ⟨x.val.val, mem_sphere_zero_iff_norm.mpr
        (le_antisymm (norm_le_one _) (by simpa [s, height, not_lt] using x.property))⟩
    have h : sᶜ.domRestrict decode = fun x => Sum.inr (e x) := by
      funext x; exact dif_neg x.property
    rw [h]; exact measurable_inr.comp (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk

/-- Exact measurable equivalence, with measurable (indeed continuous) chart inclusions. -/
def borelChart : Fiber V ≃ᵐ V ⊕ Direction V where
  toFun := decode
  invFun := Sum.elim finite boundary
  left_inv x := by
    rcases finite_or_boundary x with ⟨v, rfl⟩ | ⟨e, rfl⟩ <;> simp
  right_inv x := by cases x <;> simp
  measurable_toFun := measurable_decode
  measurable_invFun := continuous_finite.measurable.sumElim continuous_boundary.measurable

end Borel
end
end E101.Radial
