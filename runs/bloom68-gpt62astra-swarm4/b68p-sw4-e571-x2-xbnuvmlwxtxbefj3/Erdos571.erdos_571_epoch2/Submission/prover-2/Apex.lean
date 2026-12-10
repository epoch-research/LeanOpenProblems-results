import FormalConjecturesUtil

/-! # Labelled subdivision with two distinguished apices -/

namespace Erdos571.Apex
open Function SimpleGraph

/-- A bipartite graph with labelled vertices and edges, with oriented edge labels. -/
structure Pattern (V E : Type*) where
  left : E → V
  right : E → V
  cool : V → Fin 2
  hl : ∀ e, cool (left e) = 0
  hr : ∀ e, cool (right e) = 1
  sep : Injective (fun e ↦ (left e, right e))

abbrev SubVertex (V E : Type*) (k : ℕ) := (Fin 2 ⊕ V) ⊕ (E × Fin k)

namespace Pattern
variable {V E : Type*} (L : Pattern V E)

def graph : SimpleGraph V := SimpleGraph.fromRel fun x y ↦ ∃ e, x = L.left e ∧ y = L.right e

variable (k : ℕ)

def node (e : E) : Fin (k+2) → SubVertex V E k :=
  Fin.cons (.inl (.inr (L.left e)))
    (Fin.snoc (fun i ↦ Sum.inr (e,i)) (.inl (.inr (L.right e))))

/-- Vertex-spokes and consecutive path edges. `k` is the number of *intermediate*
vertices, so each old edge gives a path of `k+1` edges. -/
def subGraph : SimpleGraph (SubVertex V E k) := SimpleGraph.fromRel fun x y ↦
  (∃ z, x = .inl (.inl (L.cool z)) ∧ y = .inl (.inr z)) ∨
  (∃ e, ∃ i : Fin (k+1), x = L.node k e i.castSucc ∧ y = L.node k e i.succ)

@[simp] theorem node_zero (e : E) : L.node k e 0 = .inl (.inr (L.left e)) := by simp [node]

@[simp] theorem node_last (e : E) : L.node k e (Fin.last (k+1)) = .inl (.inr (L.right e)) := by
  rw [show Fin.last (k+1) = (Fin.last k).succ by rfl]; simp [node]

@[simp] theorem node_mid (e : E) (i : Fin k) : L.node k e i.castSucc.succ = .inr (e,i) := by
  simp [node]

/-- Encode a family of routes, including its prescribed endpoints. -/
abbrev route {W : Type*} (f : V → W) (m : E × Fin k → W) (e : E) : Fin (k+2) → W :=
  Fin.cons (f (L.left e)) (Fin.snoc (fun i ↦ m (e,i)) (f (L.right e)))

/-- The map on all named vertices. -/
abbrev totalMap {W : Type*} (a : Fin 2 → W) (f : V → W) (m : E × Fin k → W) : SubVertex V E k → W :=
  Sum.elim (Sum.elim a f) m

/-- Construct a copy from disjoint routes. The two apices are supplied by `a`. -/
theorem isContained_of_routes {W : Type*} {G : SimpleGraph W} (a : Fin 2 → W) (f : V → W)
    (m : E × Fin k → W) (hinj : Injective (totalMap k a f m))
    (hspoke : ∀ z, G.Adj (a (L.cool z)) (f z))
    (hroute : ∀ e (j : Fin (k+1)), G.Adj (L.route k f m e j.castSucc) (L.route k f m e j.succ)) :
    L.subGraph k ⊑ G := by
  let h := totalMap k a f m
  have evaln (e : E) (j : Fin (k+2)) : h (L.node k e j) = L.route k f m e j := by
    induction j using Fin.cases with
    | zero => rfl
    | succ j =>
      induction j using Fin.lastCases with
      | last => simp [h, route, node]
      | cast i => simp [h, route, node]
  have helper {x y : SubVertex V E k} (hr :
      (∃ z, x = .inl (.inl (L.cool z)) ∧ y = .inl (.inr z)) ∨
      (∃ e, ∃ i : Fin (k+1), x = L.node k e i.castSucc ∧ y = L.node k e i.succ)) :
      G.Adj (h x) (h y) := by
    rcases hr with ⟨z, rfl, rfl⟩ | ⟨e,i,rfl,rfl⟩
    · exact hspoke z
    · simpa only [evaln] using hroute e i
  refine ⟨⟨⟨h, ?_⟩, hinj⟩⟩
  intro x y hh
  rcases hh.2 with h'|h'
  · exact helper h'
  · exact (helper h').symm

end Pattern
end Erdos571.Apex
