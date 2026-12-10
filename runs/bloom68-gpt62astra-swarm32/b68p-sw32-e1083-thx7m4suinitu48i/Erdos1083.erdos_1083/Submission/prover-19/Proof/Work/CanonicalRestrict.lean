import Submission.Proof.Work.CanonicalPromote

/-! # Transport of canonical carriers under form-preserving embeddings -/

noncomputable section
namespace Erdos1083.QuadricCore
open Module Submodule LinearMap
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {B : LinearMap.BilinForm K V} {C : LinearMap.BilinForm K W}

/-- A form-preserving injective linear map preserves and reflects *both* types of
canonical carrier. The range need not be a nondegenerate subspace. -/
theorem carrier_map_iff (I : V →ₗ[K] W) (hi : Function.Injective I) (hB : ∀ x y, C (I x) (I y) = B x y)
    (e : ℕ) (J : Submodule K V) : Carrier C e (J.map I) ↔ Carrier B e J := by
  let T := J.equivMapOfInjective I hi
  have hT (x y : J) : C (T x : W) (T y : W) = B x.val y.val := hB _ _
  have hT' (x y : J.map I) : B (T.symm x : V) (T.symm y : V) = C x.val y.val := by
    rw [← hT, T.apply_symm_apply, T.apply_symm_apply]
  have hn : TotallyNull C (J.map I) ↔ TotallyNull B J := by
    refine ⟨fun h x hx y hy => ?_,fun h x hx y hy => ?_⟩
    · rw [← hB]
      exact h _ (Submodule.mem_map_of_mem hx) _ (Submodule.mem_map_of_mem hy)
    · obtain ⟨u,hu,rfl⟩ := hx
      obtain ⟨v,hv,rfl⟩ := hy
      exact (hB ..).trans (h u hu v hv)
  have hg : Nonempty (Good (C.restrict (J.map I))) ↔ Nonempty (Good (B.restrict J)) :=
    ⟨fun ⟨G⟩ => ⟨G.transfer T.symm hT'⟩,fun ⟨H⟩ => ⟨H.transfer T hT⟩⟩
  simp only [Carrier,hn,hg, T.finrank_eq]

/-- Restricting the form to a space `W` and then considering a subspace of `W` has
the same carriers (at exactly the same order) as the ambient image of that subspace. -/
theorem carrier_restrict_iff (B : LinearMap.BilinForm K V) (W : Submodule K V) (e : ℕ)
    (J : Submodule K W) : Carrier (B.restrict W) e J ↔ Carrier B e (J.map W.subtype) :=
  (carrier_map_iff W.subtype W.subtype_injective (fun _ _ => rfl) e J).symm

end Erdos1083.QuadricCore
