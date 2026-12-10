import Submission.Proof.ChordDivisorGlue

/-! # Specialization to the relative algebraic closures of the original clocks

Changing the isotropic projection does not require any extra independence or
finite-degree hypothesis. Every nonconstant is another parameter. -/
namespace Audit104.ChordDivisor
noncomputable section
open IntermediateField
variable {k Ω L : Type*} [Field k] [Field Ω] [Field L] [Algebra k Ω] [Algebra k L]

/-- Change coordinates on a one-variable algebraic function field, including
its infinite algebraic closure. -/
theorem Parameter.change {t z : L} (ht : Parameter k t) (hz : Transcendental k z) : Parameter k z :=
  (algebraicIndependent_unique_type_iff.mpr hz).isTranscendenceBasis_of_lift_trdeg_le_of_finite
    ht.lift_cardinalMk_eq_trdeg.ge

variable (k) in
abbrev curveField (x : Ω) : IntermediateField k Ω := (algebraicClosure k⟮x⟯ Ω).restrictScalars k

variable (k) in
def clock (x : Ω) : curveField k x := algebraMap k⟮x⟯ (algebraicClosure k⟮x⟯ Ω) (AdjoinSimple.gen k x)

@[simp] theorem clock_val (x : Ω) : (clock k x : Ω) = x := rfl

theorem clock_parameter {x : Ω} (hx : Transcendental k x) : Parameter k (clock k x) := by
  let I := k⟮x⟯
  let u : I := AdjoinSimple.gen k x
  have hu : Transcendental k u := fun ha ↦ hx (ha.algHom I.val)
  have hgen : k⟮u⟯ = ⊤ := by apply lift_injective; rw [lift_adjoin_simple,lift_top]; rfl
  have h := parameter_of_alg hu (by rw [hgen]; exact ⟨fun z ↦
    isAlgebraic_algebraMap (⟨z,trivial⟩ : (⊤ : IntermediateField k I))⟩)
  exact h.algebraMap_comp (A := algebraicClosure I Ω)

/-- The original hypothesis: `y` is transcendental over `k(x)`.
In particular the compositum injection is not an extra assumption. -/
theorem separate_closures [IsAlgClosed k] [CharZero k] {x y : Ω} (hy : Transcendental k⟮x⟯ y) :
    Separate (curveField k x) (curveField k y) := by
  apply separate_of_parameter _ _ (clock_parameter (hy.of_tower_top k))
  exact hy.extendScalars (algebraicClosure k⟮x⟯ Ω)

theorem curveField_closed [IsAlgClosed Ω] (x : Ω) : IsAlgClosed (curveField k x) :=
  (algebraicClosure.isAlgClosure k⟮x⟯ Ω).isAlgClosed

end
end Audit104.ChordDivisor
