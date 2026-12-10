import FormalConjecturesUtil

/-! # Triangular bipartite lift and projection of a simple graph -/

open SimpleGraph

namespace Erdos184.Tri
variable {V : Type*}

/-- A local linear order for a finite type, to be installed by `letI`. -/
@[instance_reducible] noncomputable def finiteOrder (V : Type*) [Fintype V] : LinearOrder V :=
  LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective

/-- Identify the two copies of each vertex. -/
def proj : V ⊕ V → V := Sum.elim id id
@[simp] lemma proj_inl (u : V) : proj (Sum.inl u) = u := rfl
@[simp] lemma proj_inr (u : V) : proj (Sum.inr u) = u := rfl

variable [LinearOrder V] (G : SimpleGraph V)

/-- In the triangular lift, an edge goes from a left vertex to a larger right vertex. -/
def lift : SimpleGraph (V ⊕ V) where
  Adj
    | Sum.inl a, Sum.inr b => G.Adj a b ∧ a < b
    | Sum.inr b, Sum.inl a => G.Adj a b ∧ a < b
    | _, _ => False
  symm.symm := by rintro (a | a) (b | b) <;> exact id
  loopless.irrefl := by rintro (a | a) <;> exact id

@[simp] lemma lift_inl_inr {a b : V} : (lift G).Adj (.inl a) (.inr b) ↔ G.Adj a b ∧ a < b := Iff.rfl
@[simp] lemma lift_inr_inl {a b : V} : (lift G).Adj (.inr b) (.inl a) ↔ G.Adj a b ∧ a < b := Iff.rfl
@[simp] lemma lift_inl_inl (a b : V) : ¬(lift G).Adj (.inl a) (.inl b) := id
@[simp] lemma lift_inr_inr (a b : V) : ¬(lift G).Adj (.inr a) (.inr b) := id

/-- Canonically lift an unordered pair to one left and one right endpoint. -/
def up (e : Sym2 V) : Sym2 (V ⊕ V) := s(.inl e.inf, .inr e.sup)

@[simp] lemma proj_up (e : Sym2 V) : (up e).map proj = e :=
  Sym2.sortEquiv.symm_apply_apply e

lemma up_mem {e : Sym2 V} (he : e ∈ G.edgeSet) : up e ∈ (lift G).edgeSet := by
  induction e using Sym2.ind with
  | _ a b =>
    change G.Adj a b at he
    obtain h | h := lt_or_gt_of_ne he.ne
    · simpa [up, h.le] using And.intro he h
    · simpa [up, h.le] using And.intro he.symm h

lemma pair_inf_sup {e : Sym2 V} (he : e ∈ G.edgeSet) :
    G.Adj e.inf e.sup ∧ e.inf < e.sup := by
  exact up_mem G he


end Erdos184.Tri
