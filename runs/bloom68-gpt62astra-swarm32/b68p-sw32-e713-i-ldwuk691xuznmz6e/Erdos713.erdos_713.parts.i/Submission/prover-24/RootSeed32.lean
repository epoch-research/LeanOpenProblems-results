import Submission.ReservoirLift

/-! # A subdivision of a biclique supplies precisely the occupied flag slots

A small optional interface for root producers which construct embeddings on all of `P × T`
rather than just the incidence flags. This does not attempt to find a subdivision.
-/

open Function
namespace Erdos713.ReservoirLift
variable {P T V : Type*} {inc : P → T → Prop} {G : SimpleGraph V} {U : V → Finset V}
  {M : V → V → Finset V}

/-- Build `Seed` from two disjoint embeddings with the flags already restricted. -/
def Seed.ofFlags (r : P ⊕ T ↪ V) (w : Flag inc ↪ V) (sep : ∀ i e, r i ≠ w e)
    (mem : ∀ e, w e ∈ U (r (.inl e.1.1))) (edge : ∀ e, G.Adj (w e) (r (.inr e.1.2)))
    (apart : ∀ e f, e.1.1 = f.1.1 → e ≠ f →
      Disjoint (M (r (.inl e.1.1)) (w e)) (M (r (.inl f.1.1)) (w f))) : Seed inc G U M where
  anchor p := r (.inl p)
  line l := r (.inr l)
  port := w
  inj := by
    have h : Sum.elim (fun p ↦ r (.inl p)) (fun l ↦ r (.inr l)) = (r : P ⊕ T → V) := by
      funext i; cases i <;> rfl
    rw [h]; exact r.injective.sumElim w.injective sep
  port_mem := mem
  port_line := edge
  apart := apart

/-- Complete biclique subdivision variant: the inner vertices lie in the pools of both roots.
    Only actual incidences need the same-anchor disjoint-mask test. -/
def Seed.ofBiclique (r : P ⊕ T ↪ V) (w : P × T ↪ V) (sep : ∀ i e, r i ≠ w e)
    (left : ∀ p l, inc p l → w (p,l) ∈ U (r (.inl p)))
    (right : ∀ p l, inc p l → w (p,l) ∈ U (r (.inr l)))
    (neighbor : ∀ l x, x ∈ U (r (.inr l)) → G.Adj (r (.inr l)) x)
    (apart : ∀ p l l', inc p l → inc p l' → l ≠ l' →
      Disjoint (M (r (.inl p)) (w (p,l))) (M (r (.inl p)) (w (p,l')))) : Seed inc G U M :=
  Seed.ofFlags r ((⟨Subtype.val,Subtype.val_injective⟩ : Flag inc ↪ P × T).trans w) (fun i e ↦ sep i e.1)
    (fun e ↦ left _ _ e.2) (fun e ↦ (neighbor _ _ (right _ _ e.2)).symm) (by
      rintro ⟨⟨p,l⟩,hl⟩ ⟨⟨q,l'⟩,hl'⟩ hp hne
      change p = q at hp; subst q
      exact apart p l l' hl hl' (fun h ↦ hne (Subtype.ext (Prod.ext rfl h))))

end Erdos713.ReservoirLift
#print axioms Erdos713.ReservoirLift.Seed.ofBiclique
