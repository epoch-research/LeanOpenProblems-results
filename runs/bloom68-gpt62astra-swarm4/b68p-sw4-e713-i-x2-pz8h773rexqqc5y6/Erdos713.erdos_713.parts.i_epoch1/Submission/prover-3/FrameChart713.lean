import Submission.FrameDefs713
import Submission.LatinInterBasic713

/-!
# The partial Latin table of a graph chart

Rows, columns and symbols are independently named members of the three
neighborhoods. Off-image labels and failed unique intersections give holes;
no row or column is completed arbitrarily. All entries are determined by the
host graph and by the fixed neighborhood encodings, not by a chosen packing
of frames.
-/

namespace Erdos713.FrameInter

open scoped Classical
open LatinInter
noncomputable section

variable {V : Type*} (G : SimpleGraph V)

/-- The maximum-degree bound written without any adjacency-decision argument. -/
abbrev DegreeBound (m : ℕ) := ∀ v : V, (G.neighborSet v).ncard ≤ m

variable [Fintype V] {m : ℕ}

theorem degreeBound_of_maxDegree [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ m) : DegreeBound G m := by
  intro v
  rw [← Set.fintypeCard_eq_ncard, G.card_neighborSet_eq_degree]
  exact (G.degree_le_maxDegree v).trans hΔ

variable (D : DegreeBound G m)

/-- Each pencil is embedded separately into the padded alphabet. -/
def encode (x : V) : G.neighborSet x ↪ Fin m :=
  (Fintype.equivFin (G.neighborSet x)).toEmbedding.trans
    (Fin.castLEEmb ((Set.fintypeCard_eq_ncard _).le.trans (D x)))

/-- Total decoder; on a hole its arbitrary value is irrelevant. -/
def decode (x : V) (i : Fin m) : V :=
  if h : ∃ a : G.neighborSet x, encode G D x a = i then h.choose.val else x

@[simp] theorem decode_encode (x : V) (r : G.neighborSet x) :
    decode G D x (encode G D x r) = r := by
  have h : ∃ a, encode G D x a = encode G D x r := ⟨r, rfl⟩
  exact (dif_pos h).trans (congrArg Subtype.val ((encode G D x).injective h.choose_spec))

/-- A graph-defined filled entry, before collapsing to an `Option`.
`u = (l,X,Y,Z)`; use the row/column/symbol pencils of `X/Y/Z`. -/
def Entry (u : Quad V) (i j k : Fin m) : Prop :=
  ∃ (r : G.neighborSet u.2.1) (c : G.neighborSet u.2.2.1) (s : G.neighborSet u.2.2.2) (p : V),
    Cell G u p r c s ∧ encode G D u.2.1 r = i ∧ encode G D u.2.2.1 c = j ∧
      encode G D u.2.2.2 s = k

variable {G D} {u : Quad V} {i i' j j' k k' : Fin m}

/-- A row and column meet in a unique point, which has a unique symbol line. -/
theorem Entry.sym_eq (e : Entry G D u i j k) (e' : Entry G D u i j k') : k = k' := by
  obtain ⟨r, c, s, p, h, hr, hc, hs⟩ := e
  obtain ⟨r', c', s', p', h', hr', hc', hs'⟩ := e'
  obtain rfl : r = r' := (encode G D _).injective (hr.trans hr'.symm)
  obtain rfl : c = c' := (encode G D _).injective (hc.trans hc'.symm)
  obtain rfl : p = p' := h.clean.rc.eq_of_adj h.pr.symm h.pc.symm h'.pr.symm h'.pc.symm
  obtain rfl : s = s' := Subtype.ext (h.clean.pz.eq_of_adj h.ps s.property h'.ps s'.property)
  exact hs.symm.trans hs'

/-- With a row and symbol fixed the intersection fixes the column. -/
theorem Entry.col_eq (e : Entry G D u i j k) (e' : Entry G D u i j' k) : j = j' := by
  obtain ⟨r, c, s, p, h, hr, hc, hs⟩ := e
  obtain ⟨r', c', s', p', h', hr', hc', hs'⟩ := e'
  obtain rfl : r = r' := (encode G D _).injective (hr.trans hr'.symm)
  obtain rfl : s = s' := (encode G D _).injective (hs.trans hs'.symm)
  obtain rfl : p = p' := h.clean.rs.eq_of_adj h.pr.symm h.ps.symm h'.pr.symm h'.ps.symm
  obtain rfl : c = c' := Subtype.ext (h.clean.py.eq_of_adj h.pc c.property h'.pc c'.property)
  exact hc.symm.trans hc'

/-- With a column and symbol fixed the intersection fixes the row. -/
theorem Entry.row_eq (e : Entry G D u i j k) (e' : Entry G D u i' j k) : i = i' := by
  obtain ⟨r, c, s, p, h, hr, hc, hs⟩ := e
  obtain ⟨r', c', s', p', h', hr', hc', hs'⟩ := e'
  obtain rfl : c = c' := (encode G D _).injective (hc.trans hc'.symm)
  obtain rfl : s = s' := (encode G D _).injective (hs.trans hs'.symm)
  obtain rfl : p = p' := h.clean.cs.eq_of_adj h.pc.symm h.ps.symm h'.pc.symm h'.ps.symm
  obtain rfl : r = r' := Subtype.ext (h.clean.px.eq_of_adj h.pr r.property h'.pr r'.property)
  exact hr.symm.trans hr'

variable (G D)

/-- The actual partial table. `table_some_iff` fully characterizes its entries. -/
def table (u : Quad V) : Chart m := fun i j =>
  if h : ∃ k, Entry G D u i j k then some h.choose else none

@[simp] theorem table_some_iff : table G D u i j = some k ↔ Entry G D u i j k := by
  unfold table
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun e => congrArg some (h.choose_spec.sym_eq e)⟩
  · exact ⟨nofun, fun e => (h ⟨k, e⟩).elim⟩

/-- Every chart is partial Latin; holes impose no constraint. -/
theorem table_latin (u : Quad V) : Latin (table G D u) where
  row e e' := ((table_some_iff G D).mp e).col_eq ((table_some_iff G D).mp e')
  col e e' := ((table_some_iff G D).mp e).row_eq ((table_some_iff G D).mp e')

/-- A cell witness with three actual pencil lines gives a filled value at the
encoded row and column. -/
theorem table_of_cell {p : V}
    (r : G.neighborSet u.2.1) (c : G.neighborSet u.2.2.1) (s : G.neighborSet u.2.2.2)
    (h : Cell G u p r c s) :
    table G D u (encode G D _ r) (encode G D _ c) = some (encode G D _ s) :=
  (table_some_iff G D).mpr ⟨r, c, s, p, h, rfl, rfl, rfl⟩

end
end Erdos713.FrameInter
