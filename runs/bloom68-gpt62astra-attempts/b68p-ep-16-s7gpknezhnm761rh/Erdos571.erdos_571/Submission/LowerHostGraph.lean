import Submission.Base

/-! The host is the graph of a function on edge coordinates. Each input encodes
one edge, by appending the function value and cutting the resulting tuple in half. -/

namespace E571.LowerHost

abbrev Vertex (e : ℕ) (K : Type) := Bool × (Fin e → K)

theorem card_vertex (e : ℕ) (K : Type) [Fintype K] :
    Fintype.card (Vertex e K) = 2 * Fintype.card K ^ e := by
  simp [Vertex]

/-- In left-then-right order, the first `2*e-a` coordinates of the pair are the
site and the last `a` coordinates are the target. -/
def layout {a e : ℕ} (ha : a ≤ e) : Fin (2*e-a) ⊕ Fin a ≃ Fin e ⊕ Fin e :=
  (finSumFinEquiv.trans (finCongr (by omega))).trans finSumFinEquiv.symm

section Graph
variable {e w a : ℕ} (σ : Fin w ⊕ Fin a ≃ Fin e ⊕ Fin e)

/-- Read a coordinate, ordering the two vertices by the side of the first. -/
def read {B : Type} (b : Bool) (u v : Fin e → B) (q : Fin w ⊕ Fin a) : B :=
  if b then Sum.elim v u (σ q) else Sum.elim u v (σ q)

theorem map_read {B B' : Type} (g : B → B') (b : Bool) (u v : Fin e → B)
    (q : Fin w ⊕ Fin a) : g (read σ b u v q) = read σ b (g ∘ u) (g ∘ v) q := by
  cases b <;> cases h : σ q <;> simp [read, h]

variable {K : Type} (f : (Fin w → K) → Fin a → K)

private def unpack (z : Fin w → K) (j : Fin e ⊕ Fin e) : K :=
  Sum.elim z (f z) (σ.symm j)

private def left (z : Fin w → K) : Vertex e K :=
  (false, fun j => unpack σ f z (.inl j))

private def right (z : Fin w → K) : Vertex e K :=
  (true, fun j => unpack σ f z (.inr j))

def edge (z : Fin w → K) : Sym2 (Vertex e K) := s(left σ f z, right σ f z)

def graph : SimpleGraph (Vertex e K) := SimpleGraph.fromEdgeSet (Set.range (edge σ f))

private theorem read_lr (z : Fin w → K) (q : Fin w ⊕ Fin a) :
    read σ false (left σ f z).2 (right σ f z).2 q = Sum.elim z (f z) q := by
  have h : Sum.elim (left σ f z).2 (right σ f z).2 = unpack σ f z := by
    funext j; cases j <;> rfl
  simp [read, h, unpack]

theorem edge_injective : Function.Injective (edge σ f) := by
  intro x y h
  rcases Sym2.eq_iff.mp h with ⟨hl, hr⟩ | ⟨hbad, _⟩
  · funext i
    calc
      x i = read σ false (left σ f x).2 (right σ f x).2 (.inl i) := (read_lr σ f x (.inl i)).symm
      _ = read σ false (left σ f y).2 (right σ f y).2 (.inl i) := by rw [hl, hr]
      _ = y i := read_lr σ f y (.inl i)
  · exact Bool.noConfusion (congrArg Prod.fst hbad)

/-- On an actual edge, reading recovers both its unique site and its target,
regardless of the order in which the endpoints were given. -/
theorem read_adj {u v : Vertex e K} (h : (graph σ f).Adj u v) :
    ∃ z, s(u,v) = edge σ f z ∧
      ∀ q, read σ u.1 u.2 v.2 q = Sum.elim z (f z) q := by
  obtain ⟨z, hz⟩ := h.1
  refine ⟨z, hz.symm, ?_⟩
  rcases Sym2.eq_iff.mp hz.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact read_lr σ f z

open scoped Classical in
theorem card_edges [Fintype K] : (graph σ f).edgeFinset.card = Fintype.card K ^ w := by
  classical
  have he : (graph σ f).edgeFinset = Finset.univ.image (edge σ f) := by
    apply Finset.ext; intro xy
    rw [SimpleGraph.mem_edgeFinset, graph, SimpleGraph.edgeSet_fromEdgeSet]
    simp only [Set.mem_sdiff, Set.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · exact And.left
    · rintro ⟨z, rfl⟩
      refine ⟨⟨z, rfl⟩, ?_⟩
      simp [edge, Sym2.mk_isDiag_iff, left, right]
  rw [he, Finset.card_image_of_injective _ (edge_injective σ f)]
  simp

end Graph
end E571.LowerHost
