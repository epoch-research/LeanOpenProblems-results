import FormalConjecturesUtil

/-! # Transport of proper snapshots along a possibly nonconstant-linear embedding -/

namespace Erdos104.RationalSnapshot
variable {E K M : Type*} [Field E] [Field K] [Field M]

/-- A real-snapshot witness, containing a subring of regular records, not a false
full field map from `E` to the ground field. -/
structure Snapshot (E K : Type*) [Field E] [Field K] where
  ring : Subring E
  ev : ring →+* K

def Snapshot.Supports (p : Snapshot E K) (x : E) (y : K) : Prop := ∃ h : x ∈ p.ring, p.ev ⟨x,h⟩ = y

/-- Transport the *same* ordinary snapshot along a field embedding, including
embeddings which do not fix the entire original scalar field. -/
noncomputable def Snapshot.map (p : Snapshot E K) (j : E →+* M) : Snapshot M K where
  ring := p.ring.map j
  ev := p.ev.comp (p.ring.equivMapOfInjective j j.injective).symm.toRingHom

theorem Snapshot.Supports.map {p : Snapshot E K} {x : E} {a : K} (h : p.Supports x a)
    (j : E →+* M) : (p.map j).Supports (j x) a := by
  obtain ⟨hx,ha⟩ := h
  let r : p.ring := ⟨x,hx⟩
  let e := p.ring.equivMapOfInjective j j.injective
  refine ⟨(e r).2,?_⟩
  exact (congrArg p.ev (e.symm_apply_apply r)).trans ha

/-- A raw coordinate array on a proper snapshot ring, recast in the new subring,
with no change of any of its values. -/
theorem lift_array {I : Type*} (S : Subring E) (ev : S →+* K) (f : I → S) (j : E →+* M) :
    ∃ Q : Subring M, ∃ e : Q →+* K, ∃ g : I → Q,
      (∀i, (g i:M) = j (f i)) ∧ ∀i, e (g i) = ev (f i) := by
  let eqv := S.equivMapOfInjective j j.injective
  refine ⟨S.map j,ev.comp eqv.symm.toRingHom,eqv ∘ f,fun _ ↦ rfl,fun i ↦ ?_⟩
  exact congrArg ev (eqv.symm_apply_apply (f i))

end Erdos104.RationalSnapshot
