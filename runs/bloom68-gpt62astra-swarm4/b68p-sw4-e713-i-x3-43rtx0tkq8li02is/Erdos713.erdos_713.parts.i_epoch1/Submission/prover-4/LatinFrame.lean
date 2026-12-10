import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# From the split Fano graph to a partial Latin square

A `Frame G` records three directions through one label and a finite set of cells
with unique pairs of coordinates. A failed intercalate gives an ordinary copy
of `H0` in `G`; in particular the argument does not require `G` to be bipartite.
-/

namespace Erdos713.Geom

open Finset SimpleGraph

/-- In order, the points are `u,v,w,A,B,C,D`, and the lines are
`uvw,uAB,uCD,vAC,vBD,wAD,wB,wC`. -/
def linePoints (j : Fin 8) : Finset (Fin 7) :=
  ![{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5},
    {1, 4, 6}, {2, 3, 6}, {2, 4}, {2, 5}] j

/-- The (two-way) split Fano incidence graph. -/
def H0 : SimpleGraph (Fin 7 ⊕ Fin 8) where
  Adj
    | .inl i, .inr j => i ∈ linePoints j
    | .inr j, .inl i => i ∈ linePoints j
    | _, _ => False
  symm := ⟨by rintro (i | j) (i' | j') <;> exact id⟩
  loopless := ⟨by rintro (i | j) <;> exact id⟩

instance : DecidableRel H0.Adj := by
  rintro (i | j) (i' | j')
  all_goals dsimp [H0]; infer_instance

/-- All labels live in the **same** vertex type. The disjointness fields rule
out collisions even between a point and a line of the source graph. The
coordinate maps use subtypes, so their membership proofs are available by `.2`.
Only the sets in the frame need to be finite. -/
structure Frame {V : Type*} [DecidableEq V] (G : SimpleGraph V) where
  l : V
  u : V
  v : V
  w : V
  labels_nodup : [l, u, v, w].Nodup
  lu : G.Adj l u
  lv : G.Adj l v
  lw : G.Adj l w
  X : Finset V
  Y : Finset V
  Z : Finset V
  S : Finset V
  disjXY : Disjoint X Y
  disjXZ : Disjoint X Z
  disjYZ : Disjoint Y Z
  coord_labels : Disjoint (X ∪ Y ∪ Z) {l, u, v, w}
  cells_disjoint : Disjoint S ({l, u, v, w} ∪ X ∪ Y ∪ Z)
  uX : ∀ i ∈ X, G.Adj u i
  vY : ∀ j ∈ Y, G.Adj v j
  wZ : ∀ k ∈ Z, G.Adj w k
  x : S → X
  y : S → Y
  z : S → Z
  ax : ∀ a : S, G.Adj (a : V) (x a : V)
  ay : ∀ a : S, G.Adj (a : V) (y a : V)
  az : ∀ a : S, G.Adj (a : V) (z a : V)
  xy : ∀ {a b : S}, x a = x b → y a = y b → a = b
  xz : ∀ {a b : S}, x a = x b → z a = z b → a = b
  yz : ∀ {a b : S}, y a = y b → z a = z b → a = b

namespace Frame

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/- Assemble lists from disjoint palettes without doing 105 pairwise vertex
comparisons. In particular injectivity below is on the original vertex type. -/
private structure Block (s : Finset V) where
  nodes : List V
  nodup : nodes.Nodup
  mem : ∀ v ∈ nodes, v ∈ s

private def blockOfList {s : Finset V} (as : List s) (h : as.Nodup) : Block s where
  nodes := as.map Subtype.val
  nodup := h.map Subtype.val_injective
  mem := by
    intro v hv
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
    exact a.property

private def joinBlocks {s t : Finset V} (A : Block s) (B : Block t) (h : Disjoint s t) :
    Block (s ∪ t) where
  nodes := A.nodes ++ B.nodes
  nodup := A.nodup.append B.nodup (fun _ ha hb =>
    Finset.disjoint_left.mp h (A.mem _ ha) (B.mem _ hb))
  mem v hv := (List.mem_append.mp hv).elim
    (fun ha => mem_union_left _ (A.mem v ha)) (fun hb => mem_union_right _ (B.mem v hb))

/-- The slots are grouped by palette: the four fixed labels, two rows, two
columns, three symbols, and four cells. -/
private def slot : Fin 7 ⊕ Fin 8 → Fin 15 :=
  Sum.elim ![1, 2, 3, 11, 12, 13, 14] ![0, 4, 5, 6, 7, 8, 9, 10]

private theorem slot_injective : Function.Injective slot := by decide

/-- A rectangle with equal main symbols but unequal cross symbols supplies an
injective graph homomorphism. No assumptions about missing edges are used. -/
def copyOfViolation (F : Frame G) (a b c d : F.S)
    (xab : F.x a = F.x b) (xcd : F.x c = F.x d)
    (yac : F.y a = F.y c) (ybd : F.y b = F.y d)
    (zad : F.z a = F.z d) (zbc : F.z b ≠ F.z c) : H0.Copy G := by
  have rows : F.x a ≠ F.x c := by
    intro h
    have hac := F.xy h yac
    have hbd := F.xy (xab.symm.trans (h.trans xcd)) ybd
    exact zbc ((congrArg F.z hbd).trans (zad.symm.trans (congrArg F.z hac)))
  have cols : F.y a ≠ F.y b := by
    intro h
    have hab := F.xy xab h
    have hcd := F.xy xcd (yac.symm.trans (h.trans ybd))
    exact zbc ((congrArg F.z hab).symm.trans (zad.trans (congrArg F.z hcd).symm))
  have zab : F.z a ≠ F.z b := fun h => cols (congrArg F.y (F.xz xab h))
  have zac : F.z a ≠ F.z c := fun h => rows (congrArg F.x (F.yz yac h))
  let lab : Block {F.l, F.u, F.v, F.w} :=
    ⟨[F.l, F.u, F.v, F.w], F.labels_nodup, by simp⟩
  let row := blockOfList [F.x a, F.x c] (by simp [rows])
  let col := blockOfList [F.y a, F.y b] (by simp [cols])
  let sym := blockOfList [F.z a, F.z b, F.z c] (by simp [zab, zac, zbc])
  let cell := blockOfList [a, b, c, d] (by simp; grind)
  let coord := joinBlocks (joinBlocks row col F.disjXY) sym
    (Finset.disjoint_union_left.mpr ⟨F.disjXZ, F.disjYZ⟩)
  let allNodes := joinBlocks (joinBlocks lab coord F.coord_labels.symm) cell
    (by simpa only [Finset.union_assoc] using F.cells_disjoint.symm)
  let f (i : Fin 7 ⊕ Fin 8) : V := allNodes.nodes.get (slot i)
  have inc (i : Fin 7) (j : Fin 8) (h : i ∈ linePoints j) : G.Adj (f (.inl i)) (f (.inr j)) := by
    fin_cases j <;> simp [linePoints] at h <;> rcases h with rfl | rfl | rfl
    all_goals simp [f, allNodes, coord, lab, row, col, sym, cell, joinBlocks, blockOfList, slot]
    all_goals first
      | exact F.lu.symm | exact F.lv.symm | exact F.lw.symm
      | exact F.uX _ (F.x _).2 | exact F.vY _ (F.y _).2 | exact F.wZ _ (F.z _).2
      | exact F.ax _ | exact F.ay _ | exact F.az _
      | exact xab ▸ F.ax b | exact xcd ▸ F.ax d
      | exact yac ▸ F.ay c | exact ybd ▸ F.ay d | exact zad ▸ F.az d
  refine ⟨⟨f, ?_⟩, allNodes.nodup.injective_get.comp slot_injective⟩
  rintro (i | j) (i' | j') h
  · exact h.elim
  · exact inc i j' h
  · exact (inc i' j h).symm
  · exact h.elim

/-- All filled rectangles obey the intercalate rule, including degenerate ones. -/
theorem intercalate (F : Frame G) (hfree : H0.Free G) (a b c d : F.S)
    (xab : F.x a = F.x b) (xcd : F.x c = F.x d)
    (yac : F.y a = F.y c) (ybd : F.y b = F.y d) (zad : F.z a = F.z d) :
    F.z b = F.z c := by
  by_contra zbc
  exact hfree ⟨F.copyOfViolation a b c d xab xcd yac ybd zad zbc⟩

/-! ### Putting all three coordinate classes into the same alphabet -/

/-- Padded alphabet size; no lower bound on the number of cells is needed. -/
def K (F : Frame G) : ℕ := max (max F.X.card F.Y.card) F.Z.card

theorem card_X_le_K (F : Frame G) : F.X.card ≤ F.K :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem card_Y_le_K (F : Frame G) : F.Y.card ≤ F.K :=
  (le_max_right _ _).trans (le_max_left _ _)

theorem card_Z_le_K (F : Frame G) : F.Z.card ≤ F.K := le_max_right _ _

/-- In particular `Fin F.K` is nonempty whenever the frame has a cell. -/
theorem K_pos (F : Frame G) (h : F.S.Nonempty) : 0 < F.K := by
  obtain ⟨a, ha⟩ := h
  exact (Finset.card_pos.mpr ⟨_, (F.x ⟨a, ha⟩).property⟩).trans_le F.card_X_le_K

private noncomputable def pad (s : Finset V) {k : ℕ} (h : s.card ≤ k) : s ↪ Fin k :=
  s.equivFin.toEmbedding.trans (Fin.castLEEmb h)

noncomputable def rowEmb (F : Frame G) : F.X ↪ Fin F.K := pad F.X F.card_X_le_K
noncomputable def colEmb (F : Frame G) : F.Y ↪ Fin F.K := pad F.Y F.card_Y_le_K
noncomputable def symEmb (F : Frame G) : F.Z ↪ Fin F.K := pad F.Z F.card_Z_le_K

/-- Recording the three padded coordinates loses no cells. -/
noncomputable def triple (F : Frame G) : F.S ↪ Fin F.K × Fin F.K × Fin F.K where
  toFun a := (F.rowEmb (F.x a), F.colEmb (F.y a), F.symEmb (F.z a))
  inj' := fun _ _ h => F.xy (F.rowEmb.injective (congrArg Prod.fst h))
    (F.colEmb.injective (congrArg (fun t => t.2.1) h))

@[simp] theorem triple_apply (F : Frame G) (a : F.S) :
    F.triple a = (F.rowEmb (F.x a), F.colEmb (F.y a), F.symEmb (F.z a)) := rfl

/-- The finite set of `(row, column, symbol)` triples, including only occupied cells. -/
noncomputable def T (F : Frame G) : Finset (Fin F.K × Fin F.K × Fin F.K) :=
  F.S.attach.map F.triple

@[simp] theorem card_T (F : Frame G) : F.T.card = F.S.card := by simp [T]

theorem mem_T (F : Frame G) {i A s : Fin F.K} : (i, A, s) ∈ F.T ↔
    ∃ a : F.S, F.rowEmb (F.x a) = i ∧ F.colEmb (F.y a) = A ∧ F.symEmb (F.z a) = s := by
  simp only [T, Finset.mem_map, Finset.mem_attach, true_and, triple_apply, Prod.mk.injEq]

/-- At most one symbol in a cell. -/
theorem T_cell (F : Frame G) (i A s t : Fin F.K)
    (hs : (i, A, s) ∈ F.T) (ht : (i, A, t) ∈ F.T) : s = t := by
  obtain ⟨a, rfl, rfl, rfl⟩ := F.mem_T.mp hs
  obtain ⟨b, hx, hy, rfl⟩ := F.mem_T.mp ht
  rw [F.xy (F.rowEmb.injective hx) (F.colEmb.injective hy)]

/-- A symbol occurs at most once per row. -/
theorem T_row (F : Frame G) (i A B s : Fin F.K)
    (hA : (i, A, s) ∈ F.T) (hB : (i, B, s) ∈ F.T) : A = B := by
  obtain ⟨a, rfl, rfl, rfl⟩ := F.mem_T.mp hA
  obtain ⟨b, hx, rfl, hz⟩ := F.mem_T.mp hB
  rw [F.xz (F.rowEmb.injective hx) (F.symEmb.injective hz)]

/-- A symbol occurs at most once per column. -/
theorem T_col (F : Frame G) (A i j s : Fin F.K)
    (hi : (i, A, s) ∈ F.T) (hj : (j, A, s) ∈ F.T) : i = j := by
  obtain ⟨a, rfl, rfl, rfl⟩ := F.mem_T.mp hi
  obtain ⟨b, rfl, hy, hz⟩ := F.mem_T.mp hj
  rw [F.yz (F.colEmb.injective hy) (F.symEmb.injective hz)]

/-- The intercalate rule transported to membership of padded triples. -/
theorem T_rect (F : Frame G) (hfree : H0.Free G) (i j A B s t u : Fin F.K)
    (ha : (i, A, s) ∈ F.T) (hd : (j, B, s) ∈ F.T)
    (hb : (i, B, t) ∈ F.T) (hc : (j, A, u) ∈ F.T) : t = u := by
  obtain ⟨a, rfl, rfl, rfl⟩ := F.mem_T.mp ha
  obtain ⟨d, rfl, rfl, hz⟩ := F.mem_T.mp hd
  obtain ⟨b, xb, yb, rfl⟩ := F.mem_T.mp hb
  obtain ⟨c, xc, yc, rfl⟩ := F.mem_T.mp hc
  exact congrArg F.symEmb (F.intercalate hfree a b c d
    (F.rowEmb.injective xb.symm) (F.rowEmb.injective xc)
    (F.colEmb.injective yc.symm) (F.colEmb.injective yb) (F.symEmb.injective hz.symm))

/-- Finite interface in the argument order of `Latin.triples_to_almost_commuting`.
The first three Latin conditions need no freeness; only the last uses `H0`. -/
theorem exists_triples (F : Frame G) (hfree : H0.Free G) :
    ∃ T : Finset (Fin F.K × Fin F.K × Fin F.K), T.card = F.S.card ∧
      (∀ i A s t, (i, A, s) ∈ T → (i, A, t) ∈ T → s = t) ∧
      (∀ i A B s, (i, A, s) ∈ T → (i, B, s) ∈ T → A = B) ∧
      (∀ A i j s, (i, A, s) ∈ T → (j, A, s) ∈ T → i = j) ∧
      (∀ i j A B s t u, (i, A, s) ∈ T → (j, B, s) ∈ T →
        (i, B, t) ∈ T → (j, A, u) ∈ T → t = u) :=
  ⟨F.T, F.card_T, F.T_cell, F.T_row, F.T_col, F.T_rect hfree⟩

end Frame
end Erdos713.Geom
