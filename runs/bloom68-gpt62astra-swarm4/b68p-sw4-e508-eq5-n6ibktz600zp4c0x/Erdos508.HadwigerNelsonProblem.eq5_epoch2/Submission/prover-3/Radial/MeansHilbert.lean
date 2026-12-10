import Submission.Radial.Defs

/-! # The real Hilbert space of bounded fields with a mean inner product

For a scalar invariant mean `m`, bounded `E`-valued fields over `G` form a real vector
space with positive semidefinite form `m.avg (fun t => ⟪A t, B t⟫)`. Its separated
completion is a Hilbert space. Simultaneous translation preserves this form, hence
extends to an orthogonal action of `G` on this Hilbert space. No measure or topology
on `G`, separability of `E`, or interchange of two means is needed.
-/
noncomputable section
namespace Radial
namespace MeanHilbert

open scoped InnerProductSpace
open UniformSpace

universe u v
variable {G : Type u} [AddCommGroup G] {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def fields (G E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Submodule ℝ (G → E) where
  carrier := {F | ∃ C : ℝ, ∀ t, ‖F t‖ ≤ C}
  zero_mem' := ⟨0, fun _ => (norm_zero (E := E)).le⟩
  add_mem' := by
    rintro F H ⟨C,hC⟩ ⟨D,hD⟩
    exact ⟨C+D, fun t => (norm_add_le _ _).trans (add_le_add (hC t) (hD t))⟩
  smul_mem' := by
    rintro r F ⟨C,hC⟩
    exact ⟨‖r‖ * C, fun t => (norm_smul r (F t)).le.trans
      (mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _))⟩

/-- `m` is a tag, so that the seminorm below belongs to the chosen mean. -/
@[nolint unusedArguments]
private def Pre (_m : IM G) (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Type (max u v) :=
  ↥(fields G E)

variable (m : IM G)

private instance : AddCommGroup (Pre m E) := inferInstanceAs (AddCommGroup (fields G E))
private instance : Module ℝ (Pre m E) := inferInstanceAs (Module ℝ (fields G E))

private def ofFun (F : G → E) (hF : ∃ C : ℝ, ∀ t, ‖F t‖ ≤ C) : Pre m E :=
  (⟨F,hF⟩ : fields G E)

private def val (X : Pre m E) : G → E := X.1

private lemma bd_pair (X Y : Pre m E) : Bd (fun t => ⟪val m X t, val m Y t⟫_ℝ) := by
  obtain ⟨C,hC⟩ := X.2
  obtain ⟨D,hD⟩ := Y.2
  exact ⟨C*D, fun t => (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (hC t) (hD t) (norm_nonneg _) ((norm_nonneg _).trans (hC t)))⟩

private instance core : PreInnerProductSpace.Core ℝ (Pre m E) where
  inner X Y := m.avg (fun t => ⟪val m X t, val m Y t⟫_ℝ)
  conj_inner_symm X Y := by
    rw [RCLike.conj_to_real]
    congr 1; funext t; exact real_inner_comm _ _
  re_inner_nonneg X := by
    simpa only [RCLike.re_to_real, m.const] using m.mono (fun _ => 0) _
      ⟨0, fun _ => (abs_zero.le)⟩ (bd_pair m X X) (fun _ => real_inner_self_nonneg)
  add_left X Y Z := by
    change m.avg (fun t => ⟪val m X t + val m Y t, val m Z t⟫_ℝ) = _
    simp only [inner_add_left]
    exact m.add _ _ (bd_pair m X Z) (bd_pair m Y Z)
  smul_left X Y r := by
    change m.avg (fun t => ⟪r • val m X t, val m Y t⟫_ℝ) = _
    simp only [real_inner_smul_left, RCLike.conj_to_real]
    exact m.smul _ _ (bd_pair m X Y)

private instance : SeminormedAddCommGroup (Pre m E) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
private instance : InnerProductSpace ℝ (Pre m E) := .ofCore (core m)

/-- Translation by `g` on pre-Hilbert fields. -/
private def shift (g : G) : Pre m E →ₗ[ℝ] Pre m E where
  toFun X := ofFun m (fun t => val m X (t+g)) (by
    obtain ⟨C,hC⟩ := X.2; exact ⟨C, fun t => hC (t+g)⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma shift_zero (X : Pre m E) : shift m 0 X = X := by
  apply Subtype.ext
  funext t
  change val m X (t+0) = val m X t
  rw [add_zero]

private lemma shift_add (g h : G) (X : Pre m E) : shift m (g+h) X = shift m g (shift m h X) := by
  apply Subtype.ext
  funext t
  change val m X (t+(g+h)) = val m X ((t+g)+h)
  rw [add_assoc]

private def shiftIso (g : G) : Pre m E →ₗᵢ[ℝ] Pre m E :=
  (shift m g).isometryOfInner (fun X Y => m.shift _ (bd_pair m X Y) g)

/-- The completion is already separated (null fields are identified). -/
abbrev Space (m : IM G) (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Completion (Pre m E)

private def op (g : G) : Space m E →L[ℝ] Space m E :=
  (shiftIso m g).toContinuousLinearMap.completion

private lemma op_coe (g : G) (X : Pre m E) : op m g (X : Space m E) = (shift m g X : Space m E) :=
  ContinuousLinearMap.completion_apply_coe _ _

private lemma op_norm (g : G) (x : Space m E) : ‖op m g x‖ = ‖x‖ := by
  refine Completion.induction_on x (isClosed_eq (op m g).continuous.norm continuous_norm) fun X => ?_
  simp only [op_coe, Completion.norm_coe]
  exact (shiftIso m g).norm_map X

private lemma op_zero (x : Space m E) : op m 0 x = x := by
  refine Completion.induction_on x (isClosed_eq (op m 0).continuous continuous_id) fun X => ?_
  rw [op_coe, shift_zero]

private lemma op_add (g h : G) (x : Space m E) : op m (g+h) x = op m g (op m h x) := by
  refine Completion.induction_on x (isClosed_eq (op m (g+h)).continuous
    ((op m g).continuous.comp (op m h).continuous)) fun X => ?_
  rw [op_coe, op_coe, op_coe, shift_add]

private def act (g : G) : Space m E ≃ₗᵢ[ℝ] Space m E where
  toLinearEquiv :=
    { toLinearMap := (op m g).toLinearMap
      invFun := op m (-g)
      left_inv := fun x => by
        change op m (-g) (op m g x) = x
        rw [← op_add, neg_add_cancel, op_zero]
      right_inv := fun x => by
        change op m g (op m (-g) x) = x
        rw [← op_add, add_neg_cancel, op_zero] }
  norm_map' := op_norm m g

/-- The orthogonal translation representation on the completed field space. -/
def rep (m : IM G) (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Rep G (Space m E) :=
  ⟨act m, op_zero m, op_add m⟩

/-- The vector in the mean Hilbert space defined by a uniformly bounded field. -/
def embed (F : G → E) (hF : ∃ C : ℝ, ∀ t, ‖F t‖ ≤ C) : Space m E := (ofFun m F hF : Space m E)

/-- Inner products of embedded fields are given by the original scalar mean. -/
theorem inner_embed (A B : G → E) (hA : ∃ C : ℝ, ∀ t, ‖A t‖ ≤ C) (hB : ∃ C : ℝ, ∀ t, ‖B t‖ ≤ C) :
    ⟪embed m A hA, embed m B hB⟫_ℝ = m.avg (fun t => ⟪A t, B t⟫_ℝ) :=
  Completion.inner_coe _ _

/-- The squared norm is exactly the average of squared pointwise norms. -/
theorem norm_embed_sq (A : G → E) (hA : ∃ C : ℝ, ∀ t, ‖A t‖ ≤ C) :
    ‖embed m A hA‖ ^ 2 = m.avg (fun t => ‖A t‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq] using inner_embed m A A hA hA

/-- Uniform bounds on a field pass to its vector representative. -/
theorem norm_embed_le (A : G → E) {C : ℝ} (hA : ∀ t, ‖A t‖ ≤ C) :
    ‖embed m A ⟨C,hA⟩‖ ≤ C := by
  have hC := (norm_nonneg _).trans (hA 0)
  have hs (t : G) : ‖A t‖ ^ 2 ≤ C ^ 2 := by gcongr; exact hA t
  apply (sq_le_sq₀ (norm_nonneg _) hC).mp
  rw [norm_embed_sq]
  simpa only [m.const] using m.mono _ _
    ⟨C^2, fun t => (abs_of_nonneg (sq_nonneg _)).le.trans (hs t)⟩
    ⟨|C^2|, fun _ => le_rfl⟩ hs

/-- Every translated cross Gram entry is realized in a single representation. This also
controls the two self-Gram kernels (take `A = B`). -/
theorem coefficient (A B : G → E) (hA : ∃ C : ℝ, ∀ t, ‖A t‖ ≤ C) (hB : ∃ C : ℝ, ∀ t, ‖B t‖ ≤ C)
    (g h : G) : ⟪(rep m E).U g (embed m A hA), (rep m E).U h (embed m B hB)⟫_ℝ =
      m.avg (fun t => ⟪A (t+g), B (t+h)⟫_ℝ) := by
  change ⟪op m g (ofFun m A hA : Space m E), op m h (ofFun m B hB : Space m E)⟫_ℝ = _
  rw [op_coe, op_coe, Completion.inner_coe]
  rfl

end MeanHilbert

open scoped InnerProductSpace
universe u v

/-- Stationary cross coefficients of bounded Hilbert-valued fields are actual orthogonal
representation coefficients. The input inner product space need not be complete. -/
theorem exists_rep_of_cross {G : Type u} [AddCommGroup G] {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (m : IM G) (A B : G → E) (f : G → ℝ)
    (hA : ∃ C : ℝ, ∀ g, ‖A g‖ ≤ C) (hB : ∃ C : ℝ, ∀ g, ‖B g‖ ≤ C)
    (h : ∀ g t, ⟪A (g+t), B t⟫_ℝ = f g) :
    ∃ (H : Type (max u v)) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (R : Rep G H) (x y : H), ∀ g, ⟪R.U g x, y⟫_ℝ = f g := by
  let R := MeanHilbert.rep m E
  refine ⟨MeanHilbert.Space m E, inferInstance, inferInstance, inferInstance, R,
    MeanHilbert.embed m A hA, MeanHilbert.embed m B hB, ?_⟩
  intro g
  rw [← R.zero (MeanHilbert.embed m B hB)]
  change ⟪(MeanHilbert.rep m E).U g _, (MeanHilbert.rep m E).U 0 _⟫_ℝ = _
  rw [MeanHilbert.coefficient]
  simpa only [add_zero, add_comm _ g, h] using m.const (f g)

end Radial
