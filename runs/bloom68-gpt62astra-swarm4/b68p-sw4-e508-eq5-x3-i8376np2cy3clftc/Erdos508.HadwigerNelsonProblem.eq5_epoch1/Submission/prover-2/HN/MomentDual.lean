import Submission.HN.MomentLaw

/-! The actual dual of the discrete algebraic plane, with its pointwise-coordinate measurable space. -/
namespace HNFormal
open HNAudit MeasureTheory
noncomputable section
/-- Concrete character space as a subtype of the pointwise coordinate product;
its measurable space is the induced product measurable space. -/
abbrev MomentDual := {f : A → UnitAddCircle // f 0 = 0 ∧ ∀ a b : A, f (a+b) = f a + f b}

/-- The coordinate sigma-algebra is the Borel sigma-algebra of pointwise convergence. -/
theorem MomentDual.borelSpace : BorelSpace MomentDual := by
  have hcount : (A : Set ℂ).Countable := (Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraicClosure_iff.mp
  let : Countable A := hcount.to_subtype
  infer_instance

/-- Compactness of the actual dual, cut out by the closed character equations. -/
theorem MomentDual.compactSpace : CompactSpace MomentDual := isCompact_iff_compactSpace.mp
  (((isClosed_setOfPred_map_zero A UnitAddCircle).inter (isClosed_setOfPred_map_add A UnitAddCircle)).isCompact)

/-- The bundled additive hom associated to a point of the concrete dual. -/
def MomentDual.toCharacter (f : MomentDual) : A →+ UnitAddCircle :=
  ⟨⟨f.val, f.property.1⟩, f.property.2⟩

/-- Rotation on the actual dual; its evaluation at `a` is evaluation at `a*u`. -/
def MomentDual.rotate (u : A) (f : MomentDual) : MomentDual :=
  ⟨fun a => f.val (a*u), by simp [f.property.1], fun a b => by simp only [add_mul, f.property.2]⟩

theorem MomentDual.measurable_eval (a : A) : Measurable fun f : MomentDual => f.toCharacter a :=
  (measurable_pi_apply a).comp measurable_subtype_coe

theorem MomentDual.measurable_rotate (u : A) : Measurable (MomentDual.rotate u) :=
  (measurable_pi_lambda _ fun a => MomentDual.measurable_eval (a*u)).subtype_mk

theorem MomentDual.rotationInvariant {μ : Measure MomentDual}
    (hi : ∀ u : A, ‖(u:ℂ)‖=1 → Measure.map (MomentDual.rotate u) μ = μ) :
    MomentRotationInvariant μ MomentDual.toCharacter := by
  intro u hu
  calc _ = Measure.map Subtype.val (Measure.map (MomentDual.rotate u) μ) :=
         (Measure.map_map measurable_subtype_coe (MomentDual.measurable_rotate u)).symm
       _ = _ := by rw [hi u hu]; rfl
end
end HNFormal
