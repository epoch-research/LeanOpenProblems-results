import Submission.HNSix.Defs

/-! The compact space of proper colorings of the full complex plane. The
measurable structure used here is the Borel structure of the product subspace
topology (not the generally smaller product σ-algebra). -/

noncomputable section
namespace HNSix
open Set MeasureTheory

/-- The unit-distance constraints, imposed simultaneously on all pairs. -/
def properColorings : Set (ℂ → Hue) := {c | ∀ x y, dist x y = 1 → c x ≠ c y}

theorem isClosed_properColorings : IsClosed properColorings := by
  simp only [properColorings, Set.ofPred_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ => ?_
  change IsClosed ((fun c : ℂ → Hue => (c x,c y)) ⁻¹' {p : Hue × Hue | p.1 ≠ p.2})
  exact (isClosed_discrete {p : Hue × Hue | p.1 ≠ p.2}).preimage
    ((continuous_apply x).prodMk (continuous_apply y))

/-- Proper colorings, topologized by pointwise convergence. -/
def ProperColoring := ↥properColorings

namespace ProperColoring
instance : TopologicalSpace ProperColoring := inferInstanceAs (TopologicalSpace ↥properColorings)
instance : T2Space ProperColoring := inferInstanceAs (T2Space ↥properColorings)
instance : CompactSpace ProperColoring := isCompact_iff_compactSpace.mp isClosed_properColorings.isCompact
instance : MeasurableSpace ProperColoring := borel ProperColoring
instance : BorelSpace ProperColoring := ⟨rfl⟩

/-- Every fixed coordinate is continuous; this does not assert any regularity
in the plane variable `z`. -/
@[fun_prop] theorem continuous_eval (z : ℂ) : Continuous (fun ω : ProperColoring => ω.val z) :=
  (continuous_apply z).comp continuous_subtype_val

@[fun_prop] theorem measurable_eval (z : ℂ) : Measurable (fun ω : ProperColoring => ω.val z) :=
  (continuous_eval z).measurable

private def reindex (e : ℂ ≃ᵢ ℂ) (ω : ProperColoring) : ProperColoring :=
  ⟨fun z => ω.val (e z), fun x y h => ω.property _ _ ((e.dist_eq x y).trans h)⟩

private theorem continuous_reindex (e : ℂ ≃ᵢ ℂ) : Continuous (reindex e) :=
  (continuous_pi fun z => continuous_eval (e z)).subtype_mk _

/-- Pullback by a (fixed) isometry of the plane. -/
def pull (e : ℂ ≃ᵢ ℂ) : ProperColoring ≃ₜ ProperColoring where
  toFun := reindex e
  invFun := reindex e.symm
  left_inv ω := Subtype.ext (funext fun z => congrArg ω.val (e.apply_symm_apply z))
  right_inv ω := Subtype.ext (funext fun z => congrArg ω.val (e.symm_apply_apply z))
  continuous_toFun := continuous_reindex e
  continuous_invFun := continuous_reindex e.symm

/-- Pullback by `z ↦ z+a`. -/
def translate (a : ℂ) := pull (IsometryEquiv.addRight a)

@[simp] theorem translate_apply (a : ℂ) (ω : ProperColoring) (z : ℂ) :
    (translate a ω).val z = ω.val (z + a) := rfl

/-- Pullback by `z ↦ u*z` for a unit complex number. -/
def rotate (u : ℂ) (hu : ‖u‖ = 1) :=
  pull (rotation (⟨u, mem_sphere_zero_iff_norm.mpr hu⟩ : Circle)).toIsometryEquiv

@[simp] theorem rotate_apply (u : ℂ) (hu : ‖u‖ = 1) (ω : ProperColoring) (z : ℂ) :
    (rotate u hu ω).val z = ω.val (u*z) := rfl

end ProperColoring
end HNSix
