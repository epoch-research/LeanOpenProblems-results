import Submission.Radial.PoseBasic

/-!
# The Hilbert space of bounded frame readouts

The inner product of two readouts is the pose mean of their pointwise product: it
requires neither measurability nor a support restriction. The separated completion
identifies readouts whose squared difference has mean zero. Changes of frame act by
pullback; continuity in the translation or rotation parameter is not assumed.
-/

namespace Erdos508.Radial.Frames

noncomputable section

open UniformSpace (Completion)

/-- Pullback along any function preserves a uniform bound. -/
theorem ub_comp {α β E : Type*} [Norm E] {f : β → E} (hf : UB f) (φ : α → β) :
    UB (f ∘ φ) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun x => hC (φ x)⟩

private theorem ub_mul {f g : Frame → ℝ} (hf : UB f) (hg : UB g) :
    UB (fun q => f q * g q) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C * D, fun q => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC q) (hD q) (norm_nonneg _) ((norm_nonneg _).trans (hC q))

private def boundedModule : Submodule ℝ (Frame → ℝ) where
  carrier := {f | UB f}
  zero_mem' := ⟨0, fun _ => norm_zero.le⟩
  add_mem' := by
    rintro f g ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, fun q => (norm_add_le _ _).trans (add_le_add (hC q) (hD q))⟩
  smul_mem' := by
    rintro c f ⟨C, hC⟩
    exact ⟨‖c‖ * C, fun q => (norm_smul c (f q)).le.trans
      (mul_le_mul_of_nonneg_left (hC q) (norm_nonneg c))⟩

/-- Raw bounded functions, tagged by the mean that defines their seminorm. -/
@[ext] structure Readout (M : PoseMean) where
  val : Frame → ℝ
  bounded : UB val

variable (M : PoseMean)

private def readoutEquiv : Readout M ≃ boundedModule where
  toFun f := ⟨f.val, f.bounded⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (Readout M) := (readoutEquiv M).addCommGroup
instance : Module ℝ (Readout M) := (readoutEquiv M).module ℝ

private abbrev readoutCore : PreInnerProductSpace.Core ℝ (Readout M) where
  inner f g := M.mass (fun q => f.val q * g.val q)
  conj_inner_symm f g := congrArg M.mass (funext fun q => mul_comm (g.val q) (f.val q))
  re_inner_nonneg f := by
    change 0 ≤ M.mass (fun q => f.val q * f.val q)
    rw [← M.mass_const 0]
    exact M.mass_mono ⟨0, fun _ => norm_zero.le⟩ (ub_mul f.bounded f.bounded)
      (fun q => mul_self_nonneg (f.val q))
  add_left f g h := by
    change M.mass (fun q => (f.val q + g.val q) * h.val q) = _
    simp only [add_mul]
    exact M.mass_add (ub_mul f.bounded h.bounded) (ub_mul g.bounded h.bounded)
  smul_left f g c := by
    change M.mass (fun q => (c * f.val q) * g.val q) = c * _
    simp only [mul_assoc]
    exact M.mass_mul c (ub_mul f.bounded g.bounded)

instance : SeminormedAddCommGroup (Readout M) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := readoutCore M)
instance : InnerProductSpace ℝ (Readout M) := InnerProductSpace.ofCore (readoutCore M)

/-- The separated Hilbert completion for the seminorm `sqrt (M.mass (fun q => f q ^ 2))`. -/
abbrev Space := Completion (Readout M)

/-- The vector represented by a bounded frame readout. -/
def lift (f : Frame → ℝ) (hf : UB f) : Space M := ((⟨f, hf⟩ : Readout M) : Space M)

/-- On bounded representatives the Hilbert inner product is the original pose pairing. -/
@[simp] theorem inner_lift {f g : Frame → ℝ} (hf : UB f) (hg : UB g) :
    inner ℝ (lift M f hf) (lift M g hg) = M.mass (fun q => f q * g q) :=
  Completion.inner_coe (𝕜 := ℝ) (⟨f, hf⟩ : Readout M) ⟨g, hg⟩

/-- The separation quotient identifies exactly the mean-square null differences. -/
theorem lift_eq_iff {f g : Frame → ℝ} (hf : UB f) (hg : UB g) :
    lift M f hf = lift M g hg ↔ M.mass (fun q => (f q - g q) ^ 2) = 0 := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  unfold lift
  rw [← Completion.coe_sub, Completion.inner_coe]
  change M.mass (fun q => (f q - g q) * (f q - g q)) = 0 ↔ _
  simp only [pow_two]

/-- Every vector is in the closure of the represented bounded readouts. -/
theorem denseRange_lift : DenseRange (fun f : {f : Frame → ℝ // UB f} => lift M f.1 f.2) := by
  apply (Completion.denseRange_coe (α := Readout M)).mono
  rintro _ ⟨f, rfl⟩
  exact ⟨⟨f.val, f.bounded⟩, rfl⟩

private theorem lift_congr {f g : Frame → ℝ} {hf : UB f} {hg : UB g} (h : ∀ q, f q = g q) :
    lift M f hf = lift M g hg := by
  cases funext h
  rfl

private theorem on_lifts {F G : Space M → Space M} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ (f : Frame → ℝ) (hf : UB f), F (lift M f hf) = G (lift M f hf))
    (v : Space M) : F v = G v :=
  Completion.ext' hF hG (fun f => h f.val f.bounded) v

private abbrev Preserves (e : Frame ≃ Frame) :=
  ∀ {f : Frame → ℝ}, UB f → M.mass (f ∘ e) = M.mass f

/-- Mass invariance on the pointwise square makes a pullback isometric. -/
private def readoutPull (e : Frame ≃ Frame) (he : Preserves M e) : Readout M ≃ₗᵢ[ℝ] Readout M where
  toFun f := ⟨f.val ∘ e, ub_comp f.bounded e⟩
  invFun f := ⟨f.val ∘ e.symm, ub_comp f.bounded e.symm⟩
  left_inv f := Readout.ext (funext fun q => congrArg f.val (e.apply_symm_apply q))
  right_inv f := Readout.ext (funext fun q => congrArg f.val (e.symm_apply_apply q))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := congrArg Real.sqrt (he (ub_mul f.bounded f.bounded))

/-- The linear map and the equivalence on the completion both extend the same pullback. -/
private def pull (e : Frame ≃ Frame) (he : Preserves M e) : Space M ≃ₗᵢ[ℝ] Space M :=
  let i := readoutPull M e he
  let U : Readout M ≃ᵤ Readout M :=
    ⟨i.toEquiv, i.isometry.uniformContinuous, i.symm.isometry.uniformContinuous⟩
  let L := i.toLinearIsometry.toContinuousLinearMap.completion
  { L.toLinearMap, (Completion.mapEquiv U).toEquiv with
    norm_map' := i.isometry.completion_map.norm_map_of_map_zero L.map_zero }

private theorem pull_lift (e : Frame ≃ Frame) (he : Preserves M e) {f : Frame → ℝ} (hf : UB f) :
    pull M e he (lift M f hf) = lift M (f ∘ e) (ub_comp hf e) :=
  ContinuousLinearMap.completion_apply_coe (readoutPull M e he).toLinearIsometry.toContinuousLinearMap
    (⟨f, hf⟩ : Readout M)

private theorem move_zero (q : Frame) : move 0 q = q := by simp [move]

private theorem move_add (z w : ℂ) (q : Frame) : move (z + w) q = move w (move z q) := by
  simp [move, mul_add, add_assoc]

private def moveEquiv (z : ℂ) : Frame ≃ Frame where
  toFun := move z
  invFun := move (-z)
  left_inv q := by rw [← move_add, add_neg_cancel, move_zero]
  right_inv q := by rw [← move_add, neg_add_cancel, move_zero]

private def moveOp (z : ℂ) := pull M (moveEquiv z) (M.mass_move z)

private theorem moveOp_lift (z : ℂ) {f : Frame → ℝ} (hf : UB f) :
    moveOp M z (lift M f hf) = lift M (f ∘ move z) (ub_comp hf (move z)) :=
  pull_lift M (moveEquiv z) (M.mass_move z) hf

/-- Plane translations act by pullback along `move z` (with a plus sign). -/
def action : Action ℂ (Space M) where
  op := moveOp M
  op_zero := by
    refine on_lifts M (moveOp M 0).continuous continuous_id ?_
    intro f hf
    rw [moveOp_lift]
    exact lift_congr M fun q => congrArg f (move_zero q)
  op_add z w := by
    refine on_lifts M (moveOp M (z + w)).continuous
      ((moveOp M z).continuous.comp (moveOp M w).continuous) ?_
    intro f hf
    simp only [moveOp_lift]
    exact lift_congr M fun q => congrArg f (move_add z w q)

/-- Translating a represented function changes its local origin. -/
@[simp] theorem action_lift (z : ℂ) {f : Frame → ℝ} (hf : UB f) :
    (action M).op z (lift M f hf) = lift M (f ∘ move z) (ub_comp hf (move z)) :=
  moveOp_lift M z hf

/-- A translation coefficient is the mean of the two readouts at the indicated poses. -/
theorem inner_action_lift (z : ℂ) {f g : Frame → ℝ} (hf : UB f) (hg : UB g) :
    inner ℝ (lift M f hf) ((action M).op z (lift M g hg)) =
      M.mass (fun q => f q * g (move z q)) := by
  simp only [action_lift, inner_lift, Function.comp_apply]

private def turnEquiv (u : Circle) : Frame ≃ Frame where
  toFun := turn u
  invFun := turn u⁻¹
  left_inv q := by simp [turn, mul_assoc]
  right_inv q := by simp [turn, mul_assoc]

/-- Rotations act by pullback along `turn u`. -/
def rot (u : Circle) : Space M ≃ₗᵢ[ℝ] Space M := pull M (turnEquiv u) (M.mass_turn u)

/-- Rotating a represented function changes its frame orientation. -/
@[simp] theorem rot_lift (u : Circle) {f : Frame → ℝ} (hf : UB f) :
    rot M u (lift M f hf) = lift M (f ∘ turn u) (ub_comp hf (turn u)) :=
  pull_lift M (turnEquiv u) (M.mass_turn u) hf

/-- A bounded observation of the origin position alone gives a rotation-fixed vector. -/
theorem rot_lift_fst (u : Circle) (c : ℂ → ℝ) (hc : UB (fun q : Frame => c q.1)) :
    rot M u (lift M (fun q => c q.1) hc) = lift M (fun q => c q.1) hc :=
  rot_lift M u hc

/-- Covariance on the entire Hilbert space, not just on represented functions. -/
theorem hrot (u : Circle) (z : ℂ) (v : Space M) :
    rot M u ((action M).op z v) = (action M).op ((u : ℂ) * z) (rot M u v) := by
  refine on_lifts M ((rot M u).continuous.comp ((action M).op z).continuous)
    (((action M).op ((u : ℂ) * z)).continuous.comp (rot M u).continuous) ?_ v
  intro f hf
  simp only [Function.comp_apply, action_lift, rot_lift]
  apply lift_congr M
  intro q
  exact congrArg f (show move z (turn u q) = turn u (move ((u : ℂ) * z) q) by
    simp [move, turn, mul_assoc])

end

end Erdos508.Radial.Frames
