import Submission.Host

/-! # Labelled, oriented copies and connected test positions

A row is the actual vertex map: we do not divide by automorphisms or impose
any nonedge conditions. The vertices of a test need not be renamed as a
subtype of the ambient tree. Its specified `place` determines its orientation.
-/
namespace E571.Abundance
open Finset SimpleGraph
noncomputable section

universe u v
variable {A : Type u} {B : Type v} {n : ℕ}

/-- A prescribed host side for every role, consistent across each edge. -/
def Proper (T : SimpleGraph A) (c : A → Bool) : Prop := ∀ ⦃a b⦄, T.Adj a b → c a ≠ c b

/-- A labelled injective homomorphism respecting the prescribed sides. -/
structure IsCopy (T : SimpleGraph A) (H : Host n) (c : A → Bool) (f : A → Fin n) : Prop where
  inj : Function.Injective f
  adj : ∀ ⦃a b⦄, T.Adj a b → H.G.Adj (f a) (f b)
  side : ∀ a, H.side (f a) = c a

variable {T : SimpleGraph A} {Q : SimpleGraph B} {H : Host n} {c : A → Bool} {f : A → Fin n}

def IsCopy.toCopy (hf : IsCopy T H c f) : T.Copy H.G := ⟨⟨f, fun h => hf.adj h⟩, hf.inj⟩

lemma IsCopy.restrict (hf : IsCopy T H c f) (i : Q.Copy T) :
    IsCopy Q H (c ∘ i) (f ∘ i) :=
  ⟨hf.inj.comp i.injective, fun {_ _} h => hf.adj (i.toHom.map_adj h), fun v => hf.side (i v)⟩

open scoped Classical in
/-- All rows of a given oriented graph. -/
def copies [Fintype A] (T : SimpleGraph A) (H : Host n) (c : A → Bool) : Finset (A → Fin n) :=
  univ.filter (IsCopy T H c)

@[simp] lemma mem_copies [Fintype A] : f ∈ copies T H c ↔ IsCopy T H c f := by classical simp [copies]

/-- A connected graph at a specified position, with its own root labels. -/
structure Position (T : SimpleGraph A) where
  Vertex : Type v
  [finiteVertex : Fintype Vertex]
  graph : SimpleGraph Vertex
  connected : graph.Connected
  place : graph.Copy T
  roots : Finset Vertex

attribute [instance] Position.finiteVertex

namespace Position

/-- The full template itself as a test. -/
def whole [Fintype A] (T : SimpleGraph A) (hT : T.Connected) (R : Finset A) : Position T :=
  ⟨A, T, hT, .id T, R⟩

/-- A test given by a connected induced subgraph on a finite vertex set. -/
def induced (T : SimpleGraph A) (S : Finset A) (hc : (T.induce (S : Set A)).Connected)
    (R : Finset ↥S) : Position T := ⟨↥S, T.induce S, hc, .induce T S, R⟩

variable (p : Position T)

/-- Restrict a row (or a colouring) along the labelled position. -/
abbrev view {V : Type*} (g : A → V) : p.Vertex → V := g ∘ p.place

lemma isTree (hT : T.IsTree) : p.graph.IsTree :=
  ⟨p.connected, hT.isAcyclic.comap p.place.toHom p.place.injective⟩

open scoped Classical in
/-- The edge count at this position, not the edge count of the full tree. -/
def edges := p.graph.edgeFinset.card

open scoped Classical in
lemma edges_le [Fintype A] (hT : T.IsTree) : p.edges ≤ T.edgeFinset.card := by
  have h := Fintype.card_le_of_injective p.place p.place.injective
  have h₁ := (p.isTree hT).card_edgeFinset
  have h₂ := hT.card_edgeFinset
  unfold edges; omega

end Position
end
end E571.Abundance
