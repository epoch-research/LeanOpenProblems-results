import Submission.Proof.PacketPlaneFields
import Submission.Proof.RectangleIncidenceRank

/-! # From independent coordinates to separate closed marginal fields
The ambient field need not be algebraic over the union of the lists, and the
lists may be empty. This construction is applied to the three pairs, never
to a concatenation of all three marginals. -/
namespace Audit104.PacketPlane
noncomputable section
open IntermediateField RectangleIncidence Set
variable {k E : Type*} [Field k] [Field E] [Algebra k E] {ι γ : Type*}

abbrev marginal (k : Type*) [Field k] [Algebra k E] (v : ι → E) := acl k (range v)

abbrev reading (k : Type*) [Field k] [Algebra k E] (v : ι → E) (i : ι) : marginal k v := ⟨v i,subset_acl _ ⟨i,rfl⟩⟩

theorem marginal_basis {v : ι → E} (hi : AlgebraicIndependent k v) : IsTranscendenceBasis k (reading k v) := by
  let F := marginal k v
  have h : AlgebraicIndependent k (reading k v) := AlgebraicIndependent.of_comp F.val hi
  apply h.isTranscendenceBasis_iff_isAlgebraic.mpr ∘ IntermediateField.isAlgebraic_adjoin_iff_top.mp
  have eq : F.val '' range (reading k v) = range v := by rw [← range_comp]; rfl
  exact ⟨fun z ↦ mem_acl.mp ((map_mem_acl_iff F.val _ z).mp (eq ▸ z.2))⟩

theorem marginal_free [IsAlgClosed k] [CharZero k] {v : ι → E} {w : γ → E}
    (hi : AlgebraicIndependent k (Sum.elim w v)) : PairFree (marginal k v) (marginal k w) := by
  have hw : AlgebraicIndependent k w := hi.comp Sum.inl Sum.inl_injective
  have e := IntermediateField.algebraicIndependent_adjoin_iff.mpr (AlgebraicIndependent.sumElim_iff.mp hi).2
  exact pairFree_of_basis _ _ (marginal_basis hw) (e.extendScalars (algebraicClosure (adjoin k (range v)) E))

theorem marginal_closed [IsAlgClosed E] (v : ι → E) : IsAlgClosed (marginal k v) :=
  (algebraicClosure.isAlgClosure (adjoin k (range v)) E).isAlgClosed

end
end Audit104.PacketPlane
