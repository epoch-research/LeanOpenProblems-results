import Submission.Rigidity713.ChartDefs

/-! # Coordinates from the three pencils of a chart

The chosen lines are vertices of the original (not bipartite-doubled) graph.
`coord` labels the lines of each pencil independently. Linearity separates the
pencils and makes any two coordinates determine a point of `T`.
-/

open SimpleGraph Fintype
open scoped Classical

namespace Rigidity713.Chart

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ} (D : Chart G q)

/-- The chosen line joining a point of `T` to anchor `k`. -/
noncomputable def joinLine (k : Fin 3) (u : D.T) : V :=
  (D.joins u u.property k).choose

theorem joinLine_spec (k : Fin 3) (u : D.T) :
    G.Adj (D.a k) (D.joinLine k u) ∧ G.Adj (u : V) (D.joinLine k u) ∧ D.joinLine k u ≠ D.o :=
  (D.joins u u.property k).choose_spec

/-- A pencil has at most `q` lines; even the unused line `o` fits in this labeling. -/
noncomputable def pencilLabel (k : Fin 3) : G.neighborSet (D.a k) ↪ Fin q :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [G.card_neighborSet_eq_degree, Fintype.card_fin]
    exact D.bound k))

noncomputable def coord (k : Fin 3) (u : D.T) : Fin q :=
  D.pencilLabel k ⟨D.joinLine k u, (D.joinLine_spec k u).1⟩

theorem coord_eq_iff (k : Fin 3) {u v : D.T} :
    D.coord k u = D.coord k v ↔ D.joinLine k u = D.joinLine k v := by
  constructor
  · intro h
    exact congrArg Subtype.val ((D.pencilLabel k).injective h)
  · intro h
    exact congrArg (D.pencilLabel k) (Subtype.ext h)

theorem adj_joinLine_of_coord_eq (k : Fin 3) {u v : D.T} (h : D.coord k u = D.coord k v) :
    G.Adj (u : V) (D.joinLine k v) := by
  rw [← (D.coord_eq_iff k).mp h]
  exact (D.joinLine_spec k u).2.1

/-- Two different anchors already have `o` as a common neighbour. -/
theorem joinLine_ne_of_pencil_ne (hl : Linear G) {k l : Fin 3} (hkl : k ≠ l) (u v : D.T) :
    D.joinLine k u ≠ D.joinLine l v := by
  intro h
  apply (D.joinLine_spec k u).2.2
  exact hl (D.a.injective.ne hkl) (D.joinLine_spec k u).1 (h ▸ (D.joinLine_spec l v).1)
    (D.flags k) (D.flags l)

/-- An axis cannot be any anchor: it is incident with the point used to choose it. -/
theorem joinLine_ne_anchor (k l : Fin 3) (u : D.T) : D.joinLine k u ≠ D.a l := by
  intro h
  exact ((D.clean u u.property).2 l).2 (h ▸ (D.joinLine_spec k u).2.1.symm)

/-- Nor can an axis have the same vertex label as any clean affine point. -/
theorem joinLine_ne_point (k : Fin 3) (u v : D.T) : D.joinLine k u ≠ (v : V) := by
  intro h
  exact ((D.clean v v.property).2 k).2 (h ▸ (D.joinLine_spec k u).1)

/-- A pair of axes from distinct pencils has at most one common affine point. -/
theorem eq_of_two_coords (hl : Linear G) {k l : Fin 3} (hkl : k ≠ l) {u v : D.T}
    (hk : D.coord k u = D.coord k v) (hl' : D.coord l u = D.coord l v) : u = v :=
  Subtype.ext (hl (D.joinLine_ne_of_pencil_ne hl hkl u u)
    (D.joinLine_spec k u).2.1.symm (D.joinLine_spec l u).2.1.symm
    (D.adj_joinLine_of_coord_eq k hk.symm).symm (D.adj_joinLine_of_coord_eq l hl'.symm).symm)

end Rigidity713.Chart
