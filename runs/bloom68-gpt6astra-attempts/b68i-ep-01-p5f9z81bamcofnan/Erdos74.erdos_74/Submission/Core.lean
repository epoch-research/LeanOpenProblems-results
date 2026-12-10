import FormalConjecturesUtil

/-! Binary cut bounds and closed graph balls used in the disproof. -/

open SimpleGraph

namespace E74

universe u

/-- The graph consisting of the monochromatic edges of a binary labeling. -/
def badGraph {V : Type u} (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x = c y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

@[simp] theorem badGraph_adj {V : Type u} (G : SimpleGraph V) (c : V → Bool) (x y : V) :
    (badGraph G c).Adj x y ↔ G.Adj x y ∧ c x = c y := Iff.rfl

noncomputable def badEdges {V : Type u} [Fintype V] (G : SimpleGraph V) (c : V → Bool) :
    Finset (Sym2 V) := by
  classical
  exact (badGraph G c).edgeFinset

/-- There is a binary labeling with at most `k` monochromatic edges. -/
def CutBound {V : Type u} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : V → Bool, (badEdges G c).card ≤ k

/-- A closed ball in the extended graph metric. -/
def cball {V : Type u} (G : SimpleGraph V) (x : V) (r : ℕ) : Set V :=
  { y | G.edist x y ≤ r }

/-- All vertices have mutual graph distance at most `D`. -/
def DiamBound {V : Type u} (G : SimpleGraph V) (D : ℕ) : Prop :=
  ∀ x y : V, G.edist x y ≤ D

/-- The exponentially buffered local condition used in recoloring. -/
def LocalSmall {V : Type u} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ x : V, ∀ m : ℕ, 2 ≤ m →
    letI := Classical.propDecidable
    CutBound (G.induce (cball G x (2 * 16 ^ m))) (m / 2)

end E74
