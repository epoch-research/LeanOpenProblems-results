import Submission.Radial.Basic

/-!
# The Hilbert space of fields for the squared-radius construction

A field is bounded in norm and vanishes outside a bounded interval; it need not be
measurable. Its squared seminorm is the `Length` mass of its pointwise squared norm.
`Squared.Space M H` is the **separated completion** for this seminorm. Translation
invariance of `M`, not any continuity in the translation parameter, is what allows us
to construct `Squared.action M H`.
-/

namespace Erdos508.Radial.Squared

noncomputable section

universe u

private theorem test_zero (E : Type*) [SeminormedAddCommGroup E] :
    Test (fun _ : ℝ => (0 : E)) :=
  ⟨⟨0, fun _ => (norm_zero).le⟩, 0, fun _ _ => rfl⟩

/-- Cutting a bounded (not necessarily measurable) field produces a test. -/
theorem test_cut {E : Type*} [SeminormedAddCommGroup E] (a b : ℝ) {f : ℝ → E} (hf : UB f) :
    Test (cut a b f) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨⟨C, fun x => ?_⟩, |a| + |b| + 1, fun x hx => ?_⟩
  · by_cases h : a ≤ x ∧ x < b
    · simpa [cut, h] using hC x
    · simpa [cut, h] using (norm_nonneg _).trans (hC x)
  · apply if_neg
    rintro ⟨hax, hxb⟩
    exact hx.not_gt (abs_lt.mpr ⟨by linarith [neg_le_abs a, abs_nonneg b],
      by linarith [le_abs_self b, abs_nonneg a]⟩)

variable (M : Length)
variable {H : Type u} [NormedAddCommGroup H]

private theorem test_shift {f : ℝ → H} (hf : Test f) (z : ℝ) :
    Test (fun x => f (x - z)) := by
  obtain ⟨⟨C, hC⟩, L, hL⟩ := hf
  refine ⟨⟨C, fun x => hC (x-z)⟩, L + |z|, fun x hx => hL _ ?_⟩
  have h := abs_add_le (x-z) z
  rw [sub_add_cancel] at h
  linarith

variable [InnerProductSpace ℝ H]

private theorem test_inner {f g : ℝ → H} (hf : Test f) (hg : Test g) :
    Test (fun x => inner ℝ (f x) (g x)) := by
  obtain ⟨⟨C, hC⟩, L, hL⟩ := hf
  obtain ⟨D, hD⟩ := hg.1
  refine ⟨⟨C * D, fun x => (norm_inner_le_norm _ _).trans ?_⟩, L, fun x hx => ?_⟩
  · exact mul_le_mul (hC x) (hD x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))
  · simp [hL x hx]

private def testModule (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Submodule ℝ (ℝ → H) where
  carrier := {f | Test f}
  zero_mem' := test_zero H
  add_mem' := by
    rintro f g ⟨⟨C, hC⟩, L, hL⟩ ⟨⟨D, hD⟩, K, hK⟩
    refine ⟨⟨C+D, fun x => (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩,
      max L K, fun x hx => ?_⟩
    simp [hL x ((le_max_left L K).trans hx), hK x ((le_max_right L K).trans hx)]
  smul_mem' := by
    rintro c f ⟨⟨C, hC⟩, L, hL⟩
    refine ⟨⟨‖c‖ * C, fun x => (norm_smul c (f x)).le.trans
      (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c))⟩, L, fun x hx => ?_⟩
    simp [hL x hx]

/-- The raw fields. Tagging this type by `M` allows different choices of the inner
product without putting competing seminorms on the same function space. -/
@[ext] structure Field (M : Length) (H : Type u) [NormedAddCommGroup H] where
  val : ℝ → H
  isTest : Test val

variable (H)

private def fieldEquiv : Field M H ≃ testModule H where
  toFun f := ⟨f.val, f.isTest⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (Field M H) := (fieldEquiv M H).addCommGroup
instance : Module ℝ (Field M H) := (fieldEquiv M H).module ℝ

private theorem mass_zero : M.mass (fun _ => (0 : ℝ)) = 0 := by
  simpa using M.mass_mul 0 (test_zero ℝ)

private abbrev fieldCore : PreInnerProductSpace.Core ℝ (Field M H) where
  inner f g := M.mass (fun x => inner ℝ (f.val x) (g.val x))
  conj_inner_symm f g := by
    change M.mass _ = M.mass _
    exact congrArg M.mass (funext fun x => real_inner_comm (f.val x) (g.val x))
  re_inner_nonneg f := by
    change 0 ≤ M.mass _
    rw [← mass_zero M]
    exact M.mass_mono (test_zero ℝ) (test_inner f.isTest f.isTest) (fun _ => real_inner_self_nonneg)
  add_left f g h := by
    change M.mass (fun x => inner ℝ (f.val x + g.val x) (h.val x)) = _
    simp only [inner_add_left]
    exact M.mass_add (test_inner f.isTest h.isTest) (test_inner g.isTest h.isTest)
  smul_left f g c := by
    change M.mass (fun x => inner ℝ (c • f.val x) (g.val x)) = c * _
    simp only [real_inner_smul_left]
    exact M.mass_mul c (test_inner f.isTest g.isTest)

instance : SeminormedAddCommGroup (Field M H) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := fieldCore M H)
instance : InnerProductSpace ℝ (Field M H) := InnerProductSpace.ofCore (fieldCore M H)

/-- The Hilbert space of fields, with zero-distance fields identified in the completion. -/
abbrev Space : Type u := UniformSpace.Completion (Field M H)

variable {M H} in
/-- Translation on raw fields; the sign convention is `f(x-z)`. -/
def Field.shift (z : ℝ) (f : Field M H) : Field M H :=
  ⟨fun x => f.val (x-z), test_shift f.isTest z⟩

private def fieldShift (z : ℝ) : Field M H →ₗᵢ[ℝ] Field M H where
  toFun := Field.shift z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    change Real.sqrt (M.mass (fun x => inner ℝ (f.val (x-z)) (f.val (x-z)))) =
      Real.sqrt (M.mass (fun x => inner ℝ (f.val x) (f.val x)))
    apply congrArg Real.sqrt
    simpa only [sub_eq_add_neg] using M.mass_shift (-z) (test_inner f.isTest f.isTest)

private def shiftL (z : ℝ) : Space M H →L[ℝ] Space M H :=
  (fieldShift M H z).toContinuousLinearMap.completion

private theorem shiftL_coe (z : ℝ) (f : Field M H) :
    shiftL M H z (f : Space M H) = (f.shift z : Space M H) :=
  ContinuousLinearMap.completion_apply_coe _ _

private theorem shiftL_zero (v : Space M H) : shiftL M H 0 v = v := by
  induction v using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (shiftL M H 0).continuous continuous_id
  | ih f =>
    rw [shiftL_coe]
    have e : f.shift 0 = f := Field.ext (by funext x; simp [Field.shift])
    rw [e]

private theorem shiftL_add (z w : ℝ) (v : Space M H) :
    shiftL M H (z+w) v = shiftL M H z (shiftL M H w v) := by
  induction v using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq (shiftL M H (z+w)).continuous
      ((shiftL M H z).continuous.comp (shiftL M H w).continuous)
  | ih f =>
    rw [shiftL_coe, shiftL_coe, shiftL_coe]
    have e : f.shift (z+w) = (f.shift w).shift z := Field.ext (by
      funext x; change f.val (x-(z+w)) = f.val (x-z-w); rw [sub_add_eq_sub_sub])
    rw [e]

private theorem norm_shiftL (z : ℝ) (v : Space M H) : ‖shiftL M H z v‖ = ‖v‖ := by
  induction v using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (continuous_norm.comp (shiftL M H z).continuous) continuous_norm
  | ih f =>
    rw [shiftL_coe, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    exact (fieldShift M H z).norm_map f

/-- The real-line action by shifts on the completed space. -/
def action : Action ℝ (Space M H) where
  op z :=
    { (shiftL M H z).toLinearMap with
      invFun := shiftL M H (-z)
      left_inv := fun v => by change shiftL M H (-z) (shiftL M H z v) = v
                              rw [← shiftL_add, neg_add_cancel, shiftL_zero]
      right_inv := fun v => by change shiftL M H z (shiftL M H (-z) v) = v
                               rw [← shiftL_add, add_neg_cancel, shiftL_zero]
      norm_map' := norm_shiftL M H z }
  op_zero := shiftL_zero M H
  op_add := shiftL_add M H

/-- The shift coefficient of represented fields is exactly a `Length.mass`. -/
theorem inner_action_coe (z : ℝ) (f g : Field M H) :
    inner ℝ (f : Space M H) ((action M H).op z (g : Space M H)) =
      M.mass (fun x => inner ℝ (f.val x) (g.val (x-z))) := by
  change inner ℝ (f : Space M H) (shiftL M H z (g : Space M H)) = _
  rw [shiftL_coe, UniformSpace.Completion.inner_coe]
  rfl

end
end Erdos508.Radial.Squared
