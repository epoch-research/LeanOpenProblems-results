import Submission.HNSix.SmoothingLinear

/-! The local Banach-volume Hilbert space. Start with arbitrary bounded vector
functions of bounded support. Its form is only semidefinite: mathlib's separated
completion quotients by zero seminorm as part of the completion construction. -/
noncomputable section
namespace HNSix.Spherical
open Set UniformSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "⟪" x "," y "⟫" => inner ℝ x y

private theorem dominated {f g : ℝ → ℝ} (hg : BoxFn g) (h : ∀ t, |f t| ≤ g t) : BoxFn f := by
  obtain ⟨R,C,hR,hC,H,K⟩ := hg
  refine ⟨R,C,hR,hC,fun t => (h t).trans ((le_abs_self _).trans (H t)),fun t ht => ?_⟩
  exact abs_nonpos_iff.mp ((h t).trans_eq (K t ht))

variable (E) in
private def boxSubmodule : Submodule ℝ (ℝ → E) where
  carrier := {f | BoxFn (fun t => ‖f t‖)}
  zero_mem' := by simpa using BoxFn.zero
  add_mem' {f g} hf hg := dominated (hf.add hg) fun t => by simpa using norm_add_le (f t) (g t)
  smul_mem' a f hf := by simpa [Pi.smul_apply,norm_smul] using BoxFn.smul |a| hf

/-- The volume is a type parameter to distinguish the resulting seminorms. -/
@[nolint unusedArguments] def BoxVec (_Λ : LocalVolume) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] := ↥(boxSubmodule E)

namespace BoxVec
variable {Λ : LocalVolume}
instance : AddCommGroup (BoxVec Λ E) := inferInstanceAs (AddCommGroup ↥(boxSubmodule E))
instance : Module ℝ (BoxVec Λ E) := inferInstanceAs (Module ℝ ↥(boxSubmodule E))

def val (f : BoxVec Λ E) : ℝ → E := f.1

theorem bounded (f : BoxVec Λ E) : BoxFn (fun t => ‖f.val t‖) := f.2

theorem box_inner (f g : BoxVec Λ E) : BoxFn (fun t => ⟪f.val t,g.val t⟫) :=
  dominated (f.bounded.mul g.bounded) fun _ => abs_real_inner_le_norm _ _

instance : PreInnerProductSpace.Core ℝ (BoxVec Λ E) where
  inner f g := Λ.L (fun t => ⟪f.val t,g.val t⟫)
  conj_inner_symm f g := by simp only [conj_trivial,real_inner_comm (g.val _)]
  re_inner_nonneg f := Λ.pos (box_inner f f) fun _ => real_inner_self_nonneg
  add_left f g h := by
    change Λ.L (fun t => ⟪f.val t + g.val t,h.val t⟫) = _
    simpa only [inner_add_left] using Λ.add (box_inner f h) (box_inner g h)
  smul_left f g a := by
    change Λ.L (fun t => ⟪a • f.val t,g.val t⟫) = _
    simpa only [conj_trivial,real_inner_smul_left] using Λ.smul a (box_inner f g)

instance : SeminormedAddCommGroup (BoxVec Λ E) := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
instance : InnerProductSpace ℝ (BoxVec Λ E) := .ofCore _

theorem inner_def (f g : BoxVec Λ E) : ⟪f,g⟫ = Λ.L (fun t => ⟪f.val t,g.val t⟫) := rfl

@[ext] theorem ext {f g : BoxVec Λ E} (h : ∀ t, f.val t = g.val t) : f=g := Subtype.ext (funext h)

/-- The shift on the seminormed space of representatives. -/
def shift (s : ℝ) : BoxVec Λ E →ₗᵢ[ℝ] BoxVec Λ E where
  toFun f := ⟨fun t => f.val (t+s), f.bounded.shift s⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    let g : BoxVec Λ E := ⟨fun t => f.val (t+s),f.bounded.shift s⟩
    change ‖g‖ = ‖f‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq g, ← real_inner_self_eq_norm_sq f, inner_def, inner_def]
    exact Λ.shift s (box_inner f f)

@[simp] theorem shift_val (s : ℝ) (f : BoxVec Λ E) (t : ℝ) :
    (shift s f).val t = f.val (t+s) := rfl

/-- A bounded orbit truncated to a closed interval. -/
def cut {G : Type*} [AddCommGroup G] (Λ : LocalVolume) (π : TrRep G E) (S : E)
    (site : ℝ → G) (a b : ℝ) : BoxVec Λ E :=
  ⟨(Icc a b).indicator (fun t => π.U (site t) S), by
    apply dominated (BoxFn.smul ‖S‖ (BoxFn.box a b))
    intro t
    by_cases ht : t ∈ Icc a b <;> simp [ht,boxInd]⟩

@[simp] theorem cut_val {G : Type*} [AddCommGroup G] (π : TrRep G E) (S : E)
    (site : ℝ → G) (a b t : ℝ) :
    (cut Λ π S site a b).val t = (Icc a b).indicator (fun t => π.U (site t) S) t := rfl

end BoxVec

/-- The separated Hilbert completion (no measurability condition on representatives). -/
abbrev LocalHilbert (Λ : LocalVolume) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Completion (BoxVec Λ E)

namespace LocalHilbert
variable {Λ : LocalVolume}

private def V (s : ℝ) : LocalHilbert Λ E →L[ℝ] LocalHilbert Λ E :=
  (BoxVec.shift s).toContinuousLinearMap.completion

private theorem V_coe (s : ℝ) (f : BoxVec Λ E) : V s (f : LocalHilbert Λ E) = BoxVec.shift s f :=
  ContinuousLinearMap.completion_apply_coe _ _

private theorem V_zero (f : LocalHilbert Λ E) : V 0 f = f := by
  refine Completion.induction_on f (isClosed_eq (V 0).continuous continuous_id) fun x => ?_
  rw [V_coe]; congr 1; ext t; simp

private theorem V_add (a b : ℝ) (f : LocalHilbert Λ E) : V (a+b) f = V a (V b f) := by
  refine Completion.induction_on f (isClosed_eq (V _).continuous ((V _).continuous.comp (V _).continuous)) fun x => ?_
  simp only [V_coe]; congr 1; ext t; simp [add_assoc]

private theorem V_norm (s : ℝ) (f : LocalHilbert Λ E) : ‖V s f‖ = ‖f‖ := by
  refine Completion.induction_on f (isClosed_eq (V _).continuous.norm continuous_norm) fun x => ?_
  simp only [V_coe,Completion.norm_coe,LinearIsometry.norm_map]

/-- The representation by unitary shifts of the additive squared-radius variable. -/
def rep (Λ : LocalVolume) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    TrRep ℝ (LocalHilbert Λ E) where
  U s := { (V s).toLinearMap with
    invFun := V (-s)
    left_inv := fun f => by change V (-s) (V s f) = f; rw [← V_add, neg_add_cancel, V_zero]
    right_inv := fun f => by change V s (V (-s) f) = f; rw [← V_add, add_neg_cancel, V_zero]
    norm_map' := V_norm s }
  zero := V_zero
  add := V_add

theorem shift_inner (b a : BoxVec Λ E) (s : ℝ) :
    ⟪(b : LocalHilbert Λ E),(rep Λ E).U s (a : LocalHilbert Λ E)⟫ =
      Λ.L (fun t => ⟪b.val t,a.val (t+s)⟫) := by
  change ⟪(b : LocalHilbert Λ E), V s (a : LocalHilbert Λ E)⟫ = _
  rw [V_coe,Completion.inner_coe]; rfl

end LocalHilbert
end HNSix.Spherical
