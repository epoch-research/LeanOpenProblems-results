import Mathlib.Combinatorics.SimpleGraph.Bipartite

open SimpleGraph

namespace Erdos571.CK

/-- A template edge with its endpoints ordered from `false` to `true`. -/
abbrev OE {V : Type*} (H : SimpleGraph V) (c : V → Bool) :=
  {xy : V × V // H.Adj xy.1 xy.2 ∧ c xy.1 = false ∧ c xy.2 = true}

/-- A Boolean proper coloring, without fixing an order on colorings. -/
def IsColor {V : Type*} (H : SimpleGraph V) (c : V → Bool) : Prop :=
  ∀ ⦃x y⦄, H.Adj x y → c x ≠ c y

/-- The oriented edge type enumerates every unordered edge exactly once. -/
noncomputable def oeEquivEdgeSet {V : Type*} (H : SimpleGraph V) (c : V → Bool)
    (hc : IsColor H c) : OE H c ≃ H.edgeSet := by
  let f : OE H c → H.edgeSet := fun e => ⟨s(e.val.1, e.val.2), e.property.1⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨⟨u,v⟩, hu, hv, hw⟩ ⟨⟨x,y⟩, hx, hy, hz⟩ h
    have hsym : s(u,v) = s(x,y) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hsym with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact False.elim (Bool.false_ne_true (hv.symm.trans hz))
  · rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy : H.Adj x y := he
      have hne := hc hxy
      cases hx : c x <;> cases hy : c y
      · simp_all
      · exact ⟨⟨(x,y),hxy,hx,hy⟩,rfl⟩
      · exact ⟨⟨(y,x),hxy.symm,hy,hx⟩,Subtype.ext Sym2.eq_swap⟩
      · simp_all

@[simp] theorem oeEquivEdgeSet_val {V : Type*} (H : SimpleGraph V) (c : V → Bool)
    (hc : IsColor H c) (e : OE H c) :
    ((oeEquivEdgeSet H c hc e).val) = s(e.val.1,e.val.2) := rfl

end Erdos571.CK
