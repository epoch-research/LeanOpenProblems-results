import Submission.Proof.JetDeformReadout
import Submission.Proof.JetDeformConstants
import Submission.Proof.JetDeformWall

/-! # Generic-component first jets with a last physical specialization

Entry point: `Audit104.JetDeform.exists_minimal_lift`. Use `S.minimal hP`
as the genericity input of a later construction, and `S.deriv` for its one
derivation. No generic slice is used in constructing `S`.
-/
namespace Audit104.JetDeform
noncomputable section
/-- Optional scoped instances for concrete clients: use the same coefficient
tower as the polymorphic construction instead of a competing rat-cast map. -/
scoped instance (priority := 3000) largeAlgebra (k E : Type*) [Field k] [Field E] [Algebra k E] :
    Algebra k (Large E) := inferInstance

scoped instance (priority := 3000) coverAlgebra (k K : Type*) [Field k] [Field K] [Algebra k K]
    (L : IntermediateField (RatFunc K) (AlgebraicClosure (RatFunc K))) : Algebra k L := inferInstance
end
end Audit104.JetDeform

namespace Audit104.JetDeform.Lift
noncomputable section
open MvPolynomial Audit104.LayerWall
variable {k E K σ τ Ω : Type*} [Field k] [Field E] [Field K] [Field Ω]
  [Algebra k E] [Algebra k K] [Algebra E K] [IsAlgClosed K]
  {s : σ → E} {D : Derivation k E E} {P : Ideal (MvPolynomial σ k)} (S : Lift K s D P)

/-- The same nonzero physical equation works for every tuple of rational
positions and their velocities satisfying the given equation upstairs. Its
coefficients may start in *any* receiving field (e.g. the algebraically
closed constants of a subsequent slice). The denominator condition is at
the physical input. No field map from the receiving field to `E` is needed. -/
theorem specialize_first_jet (j : S.field →+* Ω) {H : MvPolynomial (τ ⊕ τ) Ω} (hH : H ≠ 0) :
    ∃ h : MvPolynomial (τ ⊕ τ) E, h ≠ 0 ∧ h.totalDegree ≤ H.totalDegree ∧
    ∀ (p q : τ → MvPolynomial σ k), (∀ i, aeval s (q i) ≠ 0) →
      let x := fun i ↦ aeval S.point (p i) / aeval S.point (q i)
      let a := fun i ↦ aeval s (p i) / aeval s (q i)
      eval (j ∘ Sum.elim x (S.deriv ∘ x)) H = 0 → eval (Sum.elim a (D ∘ a)) h = 0 := by
  obtain ⟨h,hn,hd,he⟩ := specialize_physical S.place j (algebraMap E K) hH
  refine ⟨h,hn,hd,fun p q hq ↦ he _ _ ?_⟩
  rintro (i | i)
  · exact (S.reads_fraction (p i) (q i) (hq i)).1
  · exact (S.reads_fraction (p i) (q i) (hq i)).2
end
end Audit104.JetDeform.Lift
