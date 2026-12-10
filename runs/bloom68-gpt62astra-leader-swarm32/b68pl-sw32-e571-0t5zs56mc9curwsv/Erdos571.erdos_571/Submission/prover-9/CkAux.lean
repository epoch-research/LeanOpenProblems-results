import FormalConjecturesUtil

/-! # Bipartite auxiliary graph with one edge per surviving path

If the surviving paths are indexed by a type `P` and the ordered left/right
endpoint pair determines the path, then turn this data into an ordinary
unweighted graph, retaining the path labels so a later graph copy can lift.
-/

namespace Erdos571.CkAux

open SimpleGraph Fintype

variable {A B P : Type*}

/-- The graph of a family of ordered pairs, with the prescribed bipartition. -/
def graph (e : P ↪ A × B) : SimpleGraph (A ⊕ B) where
  Adj
  | .inl x, .inr y | .inr y, .inl x => ∃ p, e p = (x,y)
  | _, _ => False
  symm.symm u v := by cases u <;> cases v <;> simp

@[simp] theorem graph_adj_lr (e : P ↪ A × B) {x : A} {y : B} :
    (graph e).Adj (.inl x) (.inr y) ↔ ∃ p, e p = (x,y) := .rfl
@[simp] theorem graph_adj_rl (e : P ↪ A × B) {x : A} {y : B} :
    (graph e).Adj (.inr y) (.inl x) ↔ ∃ p, e p = (x,y) := .rfl
@[simp] theorem graph_not_adj_ll (e : P ↪ A × B) (x y : A) :
    ¬(graph e).Adj (.inl x) (.inl y) := not_false
@[simp] theorem graph_not_adj_rr (e : P ↪ A × B) (x y : B) :
    ¬(graph e).Adj (.inr x) (.inr y) := not_false

theorem graph_le (e : P ↪ A × B) : graph e ≤ completeBipartiteGraph A B := by
  rintro (x|y) (x'|y') h <;> simp_all

/-- Explicit bijection from path labels to the unordered edges. -/
noncomputable def edges (e : P ↪ A × B) : P ≃ (graph e).edgeSet :=
  Equiv.ofBijective (fun p => ⟨s(Sum.inl (e p).1, Sum.inr (e p).2), show ∃ q, e q = _ from ⟨p,rfl⟩⟩) (by
    constructor
    · intro p q h
      have h' : (e p).1 = (e q).1 ∧ (e p).2 = (e q).2 := by simpa using congrArg Subtype.val h
      exact e.injective (Prod.ext h'.1 h'.2)
    · rintro ⟨s,hs⟩
      induction s with | _ u v
      change (graph e).Adj u v at hs
      rcases u with x | y <;> rcases v with x' | y'
      · exact hs.elim
      · obtain ⟨p,h⟩ := hs
        refine ⟨p,Subtype.ext ?_⟩
        simp [h]
      · obtain ⟨p,h⟩ := hs
        refine ⟨p,Subtype.ext ?_⟩
        simp [h]
      · exact hs.elim)

@[simp] theorem edges_apply (e : P ↪ A × B) (p : P) :
    ((edges e p).val : Sym2 (A ⊕ B)) = s(.inl (e p).1, .inr (e p).2) := rfl

theorem edges_symm_eq (e : P ↪ A × B) (a : (graph e).edgeSet) :
    let p := (edges e).symm a
    a.val = s(.inl (e p).1,.inr (e p).2) :=
  congrArg Subtype.val ((edges e).apply_symm_apply a).symm

theorem card_edges [Fintype P] (e : P ↪ A × B) [Fintype (graph e).edgeSet] :
    (graph e).edgeFinset.card = card P := by
  rw [edgeFinset_card, ← Fintype.card_congr (edges e)]

/-- For a copy of `H` in the auxiliary graph, its labels are all distinct. -/
noncomputable def copyLabels {T : Type*} {H : SimpleGraph T} {e : P ↪ A × B}
    (h : H.Copy (graph e)) : H.edgeSet ↪ P := h.mapEdgeSet.trans (edges e).symm.toEmbedding

theorem copyLabels_endpoints {T : Type*} {H : SimpleGraph T} {e : P ↪ A × B}
    (h : H.Copy (graph e)) (a : H.edgeSet) :
    (Sym2.map h a.val) = s(.inl (e (copyLabels h a)).1,.inr (e (copyLabels h a)).2) :=
  edges_symm_eq e (h.mapEdgeSet a)

open scoped Classical in
/-- If `H` is missing from the auxiliary graph, cap the number of surviving paths
by the usual extremal number. -/
theorem card_le_if_free [Fintype A] [Fintype B] [Fintype P] (e : P ↪ A × B)
    {T : Type*} (H : SimpleGraph T) (hf : H.Free (graph e)) :
    card P ≤ extremalNumber (card A + card B) H := by
  classical
  simpa [card_edges] using card_edgeFinset_le_extremalNumber hf

/-- A representation useful when the two parts are disjoint subsets of the
original vertices; forgetting the color tag is then injective. -/
def embedParts {V : Type*} (a b : Set V) (hab : Disjoint a b) : (a ⊕ b) ↪ V where
  toFun := Sum.elim (↑) (↑)
  inj' := by
    rintro (x|y) (x'|y') h
    · exact congrArg Sum.inl (Subtype.ext h)
    · change x.val = y'.val at h
      exact False.elim ((Set.disjoint_left.mp hab x.property) (h.symm ▸ y'.property))
    · change y.val = x'.val at h
      exact False.elim ((Set.disjoint_left.mp hab x'.property) (h ▸ y.property))
    · exact congrArg Sum.inr (Subtype.ext h)

@[simp] theorem embedParts_inl {V : Type*} {a b : Set V} (hab : Disjoint a b) (x : a) :
    embedParts a b hab (.inl x) = x.val := rfl
@[simp] theorem embedParts_inr {V : Type*} {a b : Set V} (hab : Disjoint a b) (x : b) :
    embedParts a b hab (.inr x) = x.val := rfl

end Erdos571.CkAux
