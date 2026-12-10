import Submission.AnchoredGraph.Subdivision

/-!
# Attaching an independent set of anchors

A small reusable graph construction: retain a body graph, add an independent
anchor type, and specify the anchor--body edges by a relation. Its exact edge
decomposition separates the links from the body edges.
-/

namespace Erdos571Proof
namespace AnchorExtension

open SimpleGraph

variable {A V : Type*} (H : SimpleGraph V) (link : A → V → Prop)

def Adj : (A ⊕ V) → (A ⊕ V) → Prop
  | .inl _, .inl _ => False
  | .inl a, .inr v => link a v
  | .inr v, .inl a => link a v
  | .inr v, .inr w => H.Adj v w

/-- Add independent anchors with exactly the specified links to the body. -/
def graph : SimpleGraph (A ⊕ V) where
  Adj := Adj H link
  symm := ⟨by
    rintro (a | v) (b | w) h
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (a | v) h
    · exact h
    · exact H.loopless.irrefl v h⟩

@[simp] theorem not_adj_anchors (a b : A) :
    ¬ (graph H link).Adj (.inl a) (.inl b) := id
@[simp] theorem adj_anchor_body (a : A) (v : V) :
    (graph H link).Adj (.inl a) (.inr v) ↔ link a v := Iff.rfl
@[simp] theorem adj_body_anchor (v : V) (a : A) :
    (graph H link).Adj (.inr v) (.inl a) ↔ link a v := Iff.rfl
@[simp] theorem adj_body_body (v w : V) :
    (graph H link).Adj (.inr v) (.inr w) ↔ H.Adj v w := Iff.rfl

noncomputable instance : DecidableRel (graph H link).Adj := Classical.decRel _

/-- The old graph is an induced subgraph. -/
def bodyEmbedding : H ↪g graph H link where
  toFun := Sum.inr
  inj' := Sum.inr_injective
  map_rel_iff' := Iff.rfl

/-- A link is canonically oriented from the anchor to the body. -/
def Link := {p : A × V // link p.1 p.2}

instance [Finite A] [Finite V] : Finite (Link link) := by unfold Link; infer_instance
noncomputable instance [Fintype A] [Fintype V] : Fintype (Link link) := by
  classical
  unfold Link
  infer_instance

/-- Label edges by links or by original body edges. -/
def edgeMap : Link link ⊕ H.edgeSet → (graph H link).edgeSet
  | .inl p => ⟨s(Sum.inl p.val.1, Sum.inr p.val.2), p.property⟩
  | .inr e => (bodyEmbedding H link).mapEdgeSet e

theorem edgeMap_injective : Function.Injective (edgeMap H link) := by
  rintro (p | e) (q | f) h
  · have he := Sym2.eq_iff.mp (congrArg Subtype.val h)
    rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact congrArg Sum.inl (Subtype.ext (Prod.ext (Sum.inl.inj h₁) (Sum.inr.inj h₂)))
    · cases h₁
  · rcases f with ⟨⟨v, w⟩, hf⟩
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> cases h₁
  · rcases e with ⟨⟨v, w⟩, he⟩
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · cases h₁
    · cases h₂
  · exact congrArg Sum.inr ((bodyEmbedding H link).mapEdgeSet.injective h)

theorem edgeMap_surjective : Function.Surjective (edgeMap H link) := by
  rintro ⟨⟨a | v, b | w⟩, h⟩
  · exact h.elim
  · exact ⟨.inl ⟨(a, w), h⟩, rfl⟩
  · exact ⟨.inl ⟨(b, v), h⟩, Subtype.ext Sym2.eq_swap⟩
  · exact ⟨.inr ⟨s(v, w), h⟩, rfl⟩

/-- The exact, disjoint decomposition of the edge set. -/
noncomputable def edgeEquiv : Link link ⊕ H.edgeSet ≃ (graph H link).edgeSet :=
  Equiv.ofBijective (edgeMap H link) ⟨edgeMap_injective H link, edgeMap_surjective H link⟩

theorem card_edges [Finite A] [Finite V] :
    Nat.card (graph H link).edgeSet = Nat.card (Link link) + Nat.card H.edgeSet := by
  rw [← Nat.card_congr (edgeEquiv H link), Nat.card_sum]

/-- Extend a Boolean coloring when every link joins opposite colors. -/
def bicoloring (c : H.Coloring Bool) (a : A → Bool)
    (hc : ∀ x v, link x v → a x ≠ c v) : (graph H link).Coloring Bool where
  toFun := Sum.elim a c
  map_rel' := by
    rintro (x | v) (y | w) h
    · exact h.elim
    · exact hc x w h
    · exact (hc y v h).symm
    · exact c.valid h

/-- There are no isolated anchors if every anchor has a specified neighbor. -/
theorem connected (h : H.Connected) (ha : ∀ a, ∃ v, link a v) :
    (graph H link).Connected := by
  obtain ⟨v⟩ := h.nonempty
  rw [connected_iff_exists_forall_reachable]
  refine ⟨Sum.inr v, ?_⟩
  rintro (a | w)
  · obtain ⟨w, hw⟩ := ha a
    exact ((h v w).map (bodyEmbedding H link).toHom).trans
      (show (graph H link).Adj (.inr w) (.inl a) from hw).reachable
  · exact (h v w).map (bodyEmbedding H link).toHom

@[simp] theorem mem_link_edge (p : Link link) (x : A ⊕ V) :
    x ∈ (edgeMap H link (.inl p)).val ↔ x = .inl p.val.1 ∨ x = .inr p.val.2 := by
  simp [edgeMap]

end AnchorExtension
end Erdos571Proof
