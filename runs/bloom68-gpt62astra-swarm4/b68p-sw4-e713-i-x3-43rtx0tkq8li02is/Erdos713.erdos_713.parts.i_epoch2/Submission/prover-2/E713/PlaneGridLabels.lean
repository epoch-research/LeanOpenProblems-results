import Submission.E713.PlaneGridCells

/-! A joined pencil rectangle with two distinct diagonal directions gives an ordinary,
injectively labeled `Broken` configuration. The proof checks distinctness both within
and *between* the point and line roles, which live in the very same vertex type. -/

namespace E713.Pencil.PlaneGridDetail
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {A : Axis G}

/-- A rectangle with its witnesses for the direction, occupation, and collision tests. -/
structure Frame (A : Axis G) where
  r : A.Row
  r' : A.Row
  c : A.Col
  c' : A.Col
  a : V
  b : V
  e : V
  d : V
  s : V
  t : V
  u : A.Symbol s
  w : A.Symbol t
  rowNe : r ≠ r'
  colNe : c ≠ c'
  dirS : G.Adj A.l s ∧ s ≠ A.h ∧ s ≠ A.v
  dirT : G.Adj A.l t ∧ t ≠ A.h ∧ t ≠ A.v
  offR : ¬G.Adj A.l r.val
  offR' : ¬G.Adj A.l r'.val
  offC : ¬G.Adj A.l c.val
  offC' : ¬G.Adj A.l c'.val
  offU : ¬G.Adj A.l u.val
  offW : ¬G.Adj A.l w.val
  cellA : A.cell r c = some a
  cellB : A.cell r c' = some b
  cellE : A.cell r' c = some e
  cellD : A.cell r' c' = some d
  okA : A.CornerOK a
  okB : A.CornerOK b
  okE : A.CornerOK e
  okD : A.CornerOK d
  au : G.Adj a u.val
  du : G.Adj d u.val
  bw : G.Adj b w.val
  ew : G.Adj e w.val
  noA : ¬(G.Adj a b ∧ G.Adj a e)
  noB : ¬(G.Adj b a ∧ G.Adj b d)
  noE : ¬(G.Adj e a ∧ G.Adj e d)
  noD : ¬(G.Adj d b ∧ G.Adj d e)

/-- Opposite diagonal equality would create exactly the forbidden pair of adjacencies. -/
private theorem ne_opposite {x y z w : V} (hn : ¬(G.Adj x y ∧ G.Adj x z))
    (hy : G.Adj y w) (hz : G.Adj z w) : x ≠ w := by
  rintro rfl
  exact hn ⟨hy.symm,hz.symm⟩

/-- A corner cannot take the name of the infinity line, of any side, or of either
of two lines known to be distinct from it. -/
private theorem corner_not_mem_lines (r r' : A.Row) (c c' : A.Col) {x u w : V}
    (hx : A.CornerOK x) (hu : x ≠ u) (hw : x ≠ w) :
    x ∉ [A.l,r.val,r'.val,c.val,c'.val,u,w] := by
  have row (j : A.Row) : x ≠ j.val := fun he => hx.2.1 (he ▸ j.property.1)
  have col (j : A.Col) : x ≠ j.val := fun he => hx.2.2 (he ▸ j.property.1)
  simp [hx.1, row, col, hu, hw]

namespace Frame
variable (B : Frame A)

private theorem dir_nodup (hst : B.s ≠ B.t) : [A.h,A.v,B.s,B.t].Nodup := by
  simp [List.nodup_cons, A.hv, hst, B.dirS.2.1.symm, B.dirS.2.2.symm,
    B.dirT.2.1.symm, B.dirT.2.2.symm]

private theorem corner_nodup (hG : Linear G) : [B.a,B.b,B.e,B.d].Nodup := by
  have ne {r r' : A.Row} {c c' : A.Col} {p q : V} (hp : A.cell r c = some p)
      (hq : A.cell r' c' = some q) (h : r ≠ r' ∨ c ≠ c') : p ≠ q := by
    rintro rfl
    have he := cell_unique A hG hp hq
    exact h.elim (fun hn => hn he.1) (fun hn => hn he.2)
  simp [List.nodup_cons, ne B.cellA B.cellB (.inr B.colNe), ne B.cellA B.cellE (.inl B.rowNe),
    ne B.cellA B.cellD (.inl B.rowNe), ne B.cellB B.cellE (.inl B.rowNe),
    ne B.cellB B.cellD (.inl B.rowNe), ne B.cellE B.cellD (.inr B.colNe)]

private theorem line_nodup (hG : Linear G) (hst : B.s ≠ B.t) :
    [A.l,B.r.val,B.r'.val,B.c.val,B.c'.val,B.u.val,B.w.val].Nodup := by
  have rr : B.r.val ≠ B.r'.val := fun he => B.rowNe (Subtype.ext he)
  have cc : B.c.val ≠ B.c'.val := fun he => B.colNe (Subtype.ext he)
  have ru (r : A.Row) := pencil_val_ne hG A.lh B.dirS.1 B.dirS.2.1.symm r B.u
  have rw' (r : A.Row) := pencil_val_ne hG A.lh B.dirT.1 B.dirT.2.1.symm r B.w
  have cu (c : A.Col) := pencil_val_ne hG A.lv B.dirS.1 B.dirS.2.2.symm c B.u
  have cw (c : A.Col) := pencil_val_ne hG A.lv B.dirT.1 B.dirT.2.2.symm c B.w
  have uw := pencil_val_ne hG B.dirS.1 B.dirT.1 hst B.u B.w
  simp [List.nodup_cons, B.r.property.2.symm, B.r'.property.2.symm, B.c.property.2.symm,
    B.c'.property.2.symm, B.u.property.2.symm, B.w.property.2.symm, rr, cc, axis_rows_ne A hG,
    ru, rw', cu, cw, uw]

private theorem corner_line_disjoint : [B.a,B.b,B.e,B.d].Disjoint
    [A.l,B.r.val,B.r'.val,B.c.val,B.c'.val,B.u.val,B.w.val] := by
  refine List.disjoint_left.mpr ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact corner_not_mem_lines B.r B.r' B.c B.c' B.okA B.au.ne (ne_opposite B.noA B.bw B.ew)
  · exact corner_not_mem_lines B.r B.r' B.c B.c' B.okB (ne_opposite B.noB B.au B.du) B.bw.ne
  · exact corner_not_mem_lines B.r B.r' B.c B.c' B.okE (ne_opposite B.noE B.au B.du) B.ew.ne
  · exact corner_not_mem_lines B.r B.r' B.c B.c' B.okD B.du.ne (ne_opposite B.noD B.bw B.ew)

/-- Every direction is on `l`, while none of the corners or line labels is on `l`.
For the label `l` itself this uses looplessness, not a type distinction. -/
private theorem dir_disjoint (hG : Linear G) : [A.h,A.v,B.s,B.t].Disjoint
    [B.a,B.b,B.e,B.d,A.l,B.r.val,B.r'.val,B.c.val,B.c'.val,B.u.val,B.w.val] := by
  refine List.disjoint_left.mpr ?_
  intro x hx hy
  have hon : G.Adj A.l x := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [A.lh,A.lv,B.dirS.1,B.dirT.1]
  have hoff : ¬G.Adj A.l x := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [cell_off A hG B.cellA, cell_off A hG B.cellB, cell_off A hG B.cellE,
      cell_off A hG B.cellD, fun h => h.ne rfl, B.offR, B.offR', B.offC, B.offC', B.offU, B.offW]
  exact hoff hon

/-- All fifteen labels are distinct as vertices of the ordinary graph. -/
theorem labels_nodup (hG : Linear G) (hst : B.s ≠ B.t) :
    [A.h,A.v,B.s,B.t,B.a,B.b,B.e,B.d,A.l,B.r.val,B.r'.val,B.c.val,B.c'.val,B.u.val,B.w.val].Nodup :=
  (B.dir_nodup hst).append
    ((B.corner_nodup hG).append (B.line_nodup hG hst) B.corner_line_disjoint) (B.dir_disjoint hG)

/-- With unequal diagonal directions the frame is a genuine (not a homomorphic)
copy of the forbidden pattern in the underlying graph. -/
def broken (hG : Linear G) (hst : B.s ≠ B.t) : Broken G where
  H := A.h
  Vv := A.v
  S := B.s
  T := B.t
  a := B.a
  b := B.b
  c := B.e
  d := B.d
  l := A.l
  r1 := B.r.val
  r2 := B.r'.val
  c1 := B.c.val
  c2 := B.c'.val
  u := B.u.val
  v := B.w.val
  inj := B.labels_nodup hG hst
  at_l := ⟨A.lh.symm,A.lv.symm,B.dirS.1.symm,B.dirT.1.symm⟩
  at_r1 := ⟨B.r.property.1,(cell_adj B.cellA).1.symm,(cell_adj B.cellB).1.symm⟩
  at_r2 := ⟨B.r'.property.1,(cell_adj B.cellE).1.symm,(cell_adj B.cellD).1.symm⟩
  at_c1 := ⟨B.c.property.1,(cell_adj B.cellA).2.symm,(cell_adj B.cellE).2.symm⟩
  at_c2 := ⟨B.c'.property.1,(cell_adj B.cellB).2.symm,(cell_adj B.cellD).2.symm⟩
  at_u := ⟨B.u.property.1,B.au,B.du⟩
  at_v := ⟨B.w.property.1,B.bw,B.ew⟩

end Frame
end
end E713.Pencil.PlaneGridDetail
