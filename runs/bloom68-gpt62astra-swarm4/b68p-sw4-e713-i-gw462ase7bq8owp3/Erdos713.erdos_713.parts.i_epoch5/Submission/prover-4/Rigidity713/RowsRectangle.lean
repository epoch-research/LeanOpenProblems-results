import Submission.Rigidity713.RowsCells

/-! # A nonclosing rectangle gives a copy of the split Fano obstruction

The four possible kinds of chart vertex are represented by `Site`. Its realization
is injective even though points and lines are vertices of the *same* simple graph.
The 15 vertices of `B` can then be named by these sites, with each incidence read
directly from a chart flag or from one of the four cells.
-/

open SimpleGraph
open scoped Classical

namespace Rigidity713.Chart

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ} (D : Chart G q)

/-- An axis is named by its pencil and a label actually used in that pencil. -/
private inductive Site (D : Chart G q) where
  | anchor (k : Fin 3)
  | point (u : D.T)
  | infinity
  | axis (k : Fin 3) (x : Set.range (D.coord k))

private noncomputable def siteValue : Site D → V
  | .anchor k => D.a k
  | .point u => u
  | .infinity => D.o
  | .axis k x => D.joinLine k x.property.choose

private theorem siteValue_injective (hl : Linear G) : Function.Injective (siteValue D)
  | .anchor k, .anchor l, h => congrArg Site.anchor (D.a.injective h)
  | .anchor k, .point u, h => False.elim (((D.clean u u.property).2 k).1 h.symm)
  | .anchor k, .infinity, h => False.elim ((D.flags k).ne h)
  | .anchor k, .axis l x, h => False.elim (D.joinLine_ne_anchor l k x.property.choose h.symm)
  | .point u, .anchor k, h => False.elim (((D.clean u u.property).2 k).1 h)
  | .point u, .point v, h => congrArg Site.point (Subtype.ext h)
  | .point u, .infinity, h => False.elim ((D.clean u u.property).1 h)
  | .point u, .axis k x, h => False.elim (D.joinLine_ne_point k x.property.choose u h.symm)
  | .infinity, .anchor k, h => False.elim ((D.flags k).ne h.symm)
  | .infinity, .point u, h => False.elim ((D.clean u u.property).1 h.symm)
  | .infinity, .infinity, _ => rfl
  | .infinity, .axis k x, h => False.elim ((D.joinLine_spec k x.property.choose).2.2 h.symm)
  | .axis l x, .anchor k, h => False.elim (D.joinLine_ne_anchor l k x.property.choose h)
  | .axis k x, .point u, h => False.elim (D.joinLine_ne_point k x.property.choose u h)
  | .axis k x, .infinity, h => False.elim ((D.joinLine_spec k x.property.choose).2.2 h)
  | .axis k x, .axis l y, h => by
    have e : k = l := by
      by_contra hkl
      exact D.joinLine_ne_of_pencil_ne hl hkl x.property.choose y.property.choose h
    subst l
    apply congrArg (Site.axis k)
    exact Subtype.ext ((x.property.choose_spec.symm.trans ((D.coord_eq_iff k).mpr h)).trans
      y.property.choose_spec)

private theorem anchor_adj_axis (k : Fin 3) (x : Set.range (D.coord k)) :
    G.Adj (siteValue D (.anchor k)) (siteValue D (.axis k x)) :=
  (D.joinLine_spec k x.property.choose).1

private theorem point_adj_axis {k : Fin 3} {u : D.T} {x : Set.range (D.coord k)}
    (h : D.coord k u = x.val) : G.Adj (siteValue D (.point u)) (siteValue D (.axis k x)) :=
  D.adj_joinLine_of_coord_eq k (h.trans x.property.choose_spec.symm)

/-- Four cells on two columns and two rows, with symbols `z,w,t,z` in reading
order, exhibit `B` whenever `z,w,t` are pairwise distinct. -/
noncomputable def copyOfRectangle (hl : Linear G) {i j h k z w t : Fin q} {P Q R S : D.T}
    (hp : D.CellAt P i h z) (hq : D.CellAt Q i k w)
    (hr : D.CellAt R j h t) (hs : D.CellAt S j k z)
    (hij : i ≠ j) (hhk : h ≠ k) (hzw : z ≠ w) (hzt : z ≠ t) (hwt : w ≠ t) : Copy B G := by
  let site : BNode → Site D
    | .a => .anchor 0
    | .b => .anchor 1
    | .c => .anchor 2
    | .p => .point P
    | .q => .point Q
    | .r => .point R
    | .s => .point S
    | .o => .infinity
    | .i => .axis 0 ⟨i, P, hp.col⟩
    | .j => .axis 0 ⟨j, S, hs.col⟩
    | .h => .axis 1 ⟨h, P, hp.row⟩
    | .k => .axis 1 ⟨k, S, hs.row⟩
    | .z => .axis 2 ⟨z, P, hp.symb⟩
    | .w => .axis 2 ⟨w, Q, hq.symb⟩
    | .t => .axis 2 ⟨t, R, hr.symb⟩
  -- A left inverse on the selected sites: use column and row to recognize the
  -- four points, and the pencil number and label to recognize an axis.
  let read : Site D → BNode
    | .anchor a => if a = 0 then .a else if a = 1 then .b else .c
    | .point u => if D.coord 0 u = i then (if D.coord 1 u = h then .p else .q)
                  else (if D.coord 1 u = h then .r else .s)
    | .infinity => .o
    | .axis a x => if a = 0 then (if x.val = i then .i else .j)
                   else if a = 1 then (if x.val = h then .h else .k)
                   else if x.val = z then .z else if x.val = w then .w else .t
  have left : Function.LeftInverse read site := by
    intro n
    cases n <;> simp +decide [read, site, hp.col, hq.col, hr.col, hs.col,
      hp.row, hq.row, hr.row, hs.row, hij.symm, hhk.symm, hzw.symm, hzt.symm, hwt.symm]
  have flag (x y : BNode) (e : BNode.flag x y) :
      G.Adj (siteValue D (site x)) (siteValue D (site y)) := by
    cases x <;> cases y <;> try exact False.elim e
    all_goals dsimp only [site]
    all_goals first
      | exact D.flags _
      | exact anchor_adj_axis D _ _
      | apply point_adj_axis D; first
        | exact hp.col | exact hp.row | exact hp.symb
        | exact hq.col | exact hq.row | exact hq.symb
        | exact hr.col | exact hr.row | exact hr.symb
        | exact hs.col | exact hs.row | exact hs.symb
  refine ⟨⟨fun n => siteValue D (site n), ?_⟩, (siteValue_injective D hl).comp left.injective⟩
  intro x y e
  exact e.elim (flag x y) (fun h => (flag y x h).symm)

end Rigidity713.Chart
