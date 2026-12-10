import Submission.E713.PlaneDefs

/-! Separation of pencils, uniqueness of occupied cells, and the partial Latin property
of a direction in a linear graph chart. No finiteness hypothesis is needed. -/

namespace E713.Pencil
noncomputable section
variable {V : Type*} {G : SimpleGraph V}

instance Axis.instFintypeSymbol [Fintype V] (A : Axis G) (i : V) : Fintype (A.Symbol i) :=
  inferInstanceAs (Fintype (pencil G i A.l))

/-- Away from the line at infinity, pencils of distinct points of that line are disjoint. -/
theorem pencil_val_ne (hG : Linear G) {l i j : V} (hi : G.Adj l i) (hj : G.Adj l j)
    (hij : i ≠ j) (r : pencil G i l) (c : pencil G j l) : r.val ≠ c.val := by
  intro he
  exact r.property.2 (hG hij r.property.1 (he ▸ c.property.1) hi.symm hj.symm)

theorem axis_rows_ne (A : Axis G) (hG : Linear G) (r : A.Row) (c : A.Col) :
    r.val ≠ c.val := pencil_val_ne hG A.lh A.lv A.hv r c

/-- Both sides of this cell are adjacent to its occupant. -/
theorem cell_adj {A : Axis G} {r : A.Row} {c : A.Col} {p : V} (h : A.cell r c = some p) :
    G.Adj r.val p ∧ G.Adj c.val p := join_adj h

theorem cell_ne_h (A : Axis G) (hG : Linear G) {r : A.Row} {c : A.Col} {p : V}
    (h : A.cell r c = some p) : p ≠ A.h := by
  rintro rfl
  exact c.property.2 (hG A.hv (cell_adj h).2.symm c.property.1 A.lh.symm A.lv.symm)

theorem cell_ne_v (A : Axis G) (hG : Linear G) {r : A.Row} {c : A.Col} {p : V}
    (h : A.cell r c = some p) : p ≠ A.v := by
  rintro rfl
  exact r.property.2 (hG A.hv r.property.1 (cell_adj h).1.symm A.lh.symm A.lv.symm)

theorem cell_off (A : Axis G) (hG : Linear G) {r : A.Row} {c : A.Col} {p : V}
    (h : A.cell r c = some p) : ¬G.Adj A.l p := by
  intro hp
  exact cell_ne_h A hG h (hG r.property.2 (cell_adj h).1 hp r.property.1.symm A.lh)

theorem cell_unique (A : Axis G) (hG : Linear G) {r r' : A.Row} {c c' : A.Col} {p : V}
    (h : A.cell r c = some p) (h' : A.cell r' c' = some p) : r = r' ∧ c = c' :=
  ⟨Subtype.ext (hG (cell_ne_h A hG h) (cell_adj h).1.symm r.property.1
      (cell_adj h').1.symm r'.property.1),
   Subtype.ext (hG (cell_ne_v A hG h) (cell_adj h).2.symm c.property.1
      (cell_adj h').2.symm c'.property.1)⟩

/-- Eliminate an occupied word entry to recover the underlying cell and its incidence
with the symbol line. -/
theorem word_some_spec {A : Axis G} {i : V} {r : A.Row} {c : A.Col} {w : A.Symbol i}
    (h : A.word i r c = some w) : ∃ p, A.cell r c = some p ∧ G.Adj p w.val := by
  cases hp : A.cell r c with
  | none => simp [Axis.word, hp] at h
  | some p =>
    refine ⟨p, rfl, ?_⟩
    cases hj : join G i p with
    | none => simp [Axis.word, hp, hj] at h
    | some u =>
      by_cases hu : G.Adj i u ∧ u ≠ A.l
      · simp [Axis.word, hp, hj, hu] at h
        cases Option.some.inj h
        exact (join_adj hj).2
      · simp [Axis.word, hp, hj, hu] at h

/-- A symbol in a direction on the line at infinity is the word entry whenever
its line goes through the underlying cell. -/
theorem word_of_adj (A : Axis G) (hG : Linear G) {i p : V} {r : A.Row} {c : A.Col}
    (hi : G.Adj A.l i) (hp : A.cell r c = some p) (w : A.Symbol i) (hw : G.Adj p w.val) :
    A.word i r c = some w := by
  have hip : i ≠ p := fun he => cell_off A hG hp (he ▸ hi)
  have hj := join_eq hG hip w.property.1 hw
  simp [Axis.word, hp, hj, w.property]
  rfl

theorem word_latin (A : Axis G) (hG : Linear G) (i : V) (h1 : G.Adj A.l i)
    (hh : i ≠ A.h) (hv : i ≠ A.v) : E713.Latin.PLatin (A.word i) := by
  constructor
  · intro r c c' w hc hc'
    obtain ⟨p,hp,hw⟩ := word_some_spec hc
    obtain ⟨q,hq,hw'⟩ := word_some_spec hc'
    have hrw := pencil_val_ne hG A.lh h1 hh.symm r w
    have : p = q := hG hrw (cell_adj hp).1 hw.symm (cell_adj hq).1 hw'.symm
    subst q
    exact (cell_unique A hG hp hq).2
  · intro r r' c w hr hr'
    obtain ⟨p,hp,hw⟩ := word_some_spec hr
    obtain ⟨q,hq,hw'⟩ := word_some_spec hr'
    have hcw := pencil_val_ne hG A.lv h1 hv.symm c w
    have : p = q := hG hcw (cell_adj hp).2 hw.symm (cell_adj hq).2 hw'.symm
    subst q
    exact (cell_unique A hG hp hq).1

end
end E713.Pencil
