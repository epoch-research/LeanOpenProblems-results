import Mathlib

namespace Erdos571Proof

/-- A finite graph whose roots and nonroots are separately indexed. -/
structure RootedGraph where
  roots : ℕ
  nonroots : ℕ
  graph : SimpleGraph (Fin roots ⊕ Fin nonroots)
  coloring : graph.Coloring (Fin 2)
  independent : ∀ i j, ¬ graph.Adj (Sum.inl i) (Sum.inl j)

namespace RootedGraph

abbrev Vertex (F : RootedGraph) := Fin F.roots ⊕ Fin F.nonroots
abbrev PowerVertex (F : RootedGraph) (t : ℕ) := Fin F.roots ⊕ (Fin t × Fin F.nonroots)

def project (F : RootedGraph) {t : ℕ} : F.PowerVertex t → F.Vertex
  | .inl r => .inl r
  | .inr (_, u) => .inr u

def compatible {r a t : ℕ} : (Fin r ⊕ (Fin t × Fin a)) → (Fin r ⊕ (Fin t × Fin a)) → Prop
  | .inr (i, _), .inr (j, _) => i = j
  | _, _ => True

def power (F : RootedGraph) (t : ℕ) : SimpleGraph (F.PowerVertex t) where
  Adj x y := F.graph.Adj (F.project x) (F.project y) ∧ compatible x y
  symm := ⟨by
    intro x y h
    refine ⟨h.1.symm, ?_⟩
    cases x with
    | inl r => cases y <;> trivial
    | inr u =>
      cases y with
      | inl r => trivial
      | inr v => exact h.2.symm⟩
  loopless := ⟨by
    intro x h
    exact F.graph.irrefl h.1⟩

noncomputable def edges (F : RootedGraph) : ℕ := by
  classical
  exact F.graph.edgeFinset.card

noncomputable def incidentEdges (F : RootedGraph) (s : Finset (Fin F.nonroots)) :
    Finset (Sym2 F.Vertex) := by
  classical
  exact F.graph.edgeFinset.filter (fun e => ∃ u ∈ s, (Sum.inr u : F.Vertex) ∈ e)

def Balanced (F : RootedGraph) : Prop :=
  ∀ s : Finset (Fin F.nonroots), F.edges * s.card ≤ F.nonroots * (F.incidentEdges s).card

def BothColors (F : RootedGraph) : Prop :=
  ∀ c : Fin 2, ∃ u : Fin F.nonroots, F.coloring (Sum.inr u) = c

end RootedGraph

def Upper {V : Type*} (H : SimpleGraph V) (r : ℝ) : Prop :=
  Asymptotics.IsBigO Filter.atTop
    (fun n : ℕ => (SimpleGraph.extremalNumber n H : ℝ))
    (fun n : ℕ => (n : ℝ) ^ r)

def Lower {V : Type*} (H : SimpleGraph V) (r : ℝ) : Prop :=
  Asymptotics.IsBigO Filter.atTop
    (fun n : ℕ => (n : ℝ) ^ r)
    (fun n : ℕ => (SimpleGraph.extremalNumber n H : ℝ))

end Erdos571Proof
