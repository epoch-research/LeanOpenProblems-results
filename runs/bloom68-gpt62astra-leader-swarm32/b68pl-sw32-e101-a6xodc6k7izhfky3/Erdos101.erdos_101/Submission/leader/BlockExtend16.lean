import Mathlib



namespace Erdos101.BlockExtend16

open TensorProduct

variable {k L V : Type*} [Field k] [Field L] [Algebra k L] [AddCommGroup V] [Module k V]


theorem extend_sup (P Q : Submodule k V) : (P ⊔ Q).baseChange L = P.baseChange L ⊔ Q.baseChange L := by
  have hh : P ⊔ Q = Submodule.span k ((P : Set V) ∪ (Q : Set V)) := by simp [Submodule.span_union]
  rw [hh, Submodule.baseChange_span, Set.image_union, Submodule.span_union,
    ← Submodule.baseChange_span, ← Submodule.baseChange_span, P.span_eq, Q.span_eq]


theorem extend_iSup {ι : Sort*} (P : ι → Submodule k V) :
    (⨆ i, P i).baseChange L = ⨆ i, (P i).baseChange L := by
  have hh : (⨆ i, P i) = Submodule.span k (⋃ i, (P i : Set V)) := by simp [Submodule.span_iUnion]
  rw [hh, Submodule.baseChange_span, Set.image_iUnion, Submodule.span_iUnion]; congr 1
  ext1 i
  rw [← Submodule.baseChange_span, (P i).span_eq]


theorem finrank_extend (P : Submodule k V) : Module.finrank L (P.baseChange L) = Module.finrank k P := by
  rw [← (Submodule.toBaseChange.toLinearEquiv L P).finrank_eq, Module.finrank_baseChange]


theorem extend_disjoint (P Q : Submodule k V) (h : Disjoint P Q) :
    Disjoint (P.baseChange L) (Q.baseChange L) := by
  have hi : Function.Injective (Q.mkQ ∘ₗ P.subtype) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro x hx
    change Q.mkQ (x : V) = 0 at hx
    have hx' := (Submodule.Quotient.mk_eq_zero Q).mp hx
    exact Subtype.ext <| Submodule.disjoint_def.mp h _ x.2 hx'
  have hi' : Function.Injective ((Q.mkQ ∘ₗ P.subtype).baseChange L) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hi
  have hz : Q.mkQ ∘ₗ Q.subtype = 0 := by ext; simp
  rw [LinearMap.baseChange_comp] at hi'
  rw [Submodule.disjoint_def]
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  apply_fun Q.mkQ.baseChange L at hv
  change (Q.mkQ.baseChange L ∘ₗ Q.subtype.baseChange L) v =
    (Q.mkQ.baseChange L ∘ₗ P.subtype.baseChange L) u at hv
  rw [← LinearMap.baseChange_comp, hz, LinearMap.baseChange_zero, LinearMap.zero_apply] at hv
  have hu := hi' ((map_zero _).trans hv)
  rw [← hu, map_zero]


theorem extend_disjoint_iff (P Q : Submodule k V) :
    Disjoint (P.baseChange L) (Q.baseChange L) ↔ Disjoint P Q := by
  refine ⟨fun h ↦ ?_, extend_disjoint _ _⟩
  rw [Submodule.disjoint_def] at h ⊢
  exact fun v hP hQ ↦ (Module.FaithfullyFlat.one_tmul_eq_zero_iff k V (A := L) v).mp <|
    h _ (Submodule.tmul_mem_baseChange_of_mem (1:L) hP) (Submodule.tmul_mem_baseChange_of_mem (1:L) hQ)


theorem pull_intersection {ι : Type*} (S : Finset ι) (P : Submodule k V) (Q : ι → Submodule k V)
    {z : L ⊗[k] V} (hz : z ≠ 0) (hx : z ∈ P.baseChange L) (hy : z ∈ ⨆ i ∈ S, (Q i).baseChange L) :
    ¬ Disjoint P (⨆ i ∈ S, Q i) := by
  intro h
  have hext := extend_disjoint (L := L) _ _ h
  rw [extend_iSup] at hext
  simp only [extend_iSup] at hext
  exact hz (Submodule.disjoint_def.mp hext _ hx hy)

end Erdos101.BlockExtend16


