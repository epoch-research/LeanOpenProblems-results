import FormalConjecturesUtil

/-!
# The two-tail non-Fano graph and the chart rectangle rule

`Mid713.F` has shores `Fin 7` (points) and `Fin 8` (lines). A filled
rectangle that violates opposite-diagonal symmetry yields a *copy*, not
necessarily an induced copy, in the host graph. No restriction on edges
other than the named incidences is needed.
-/

open Finset SimpleGraph Function

namespace Mid713

/-- Line-to-point table of the two-tail non-Fano graph. Points are indexed by
`x,y,z,p00,p01,p10,p11`; lines are indexed by `l,R0,R1,C0,C1,D,S,T`. -/
def FPoints : Fin 8 → Finset (Fin 7) :=
  ![{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4}, {2, 5}]

/-- Split the Fano line through `z,p01,p10` into two distinct tails. -/
def F : SimpleGraph (Fin 7 ⊕ Fin 8) where
  Adj
    | .inl i, .inr j | .inr j, .inl i => i ∈ FPoints j
    | _, _ => False
  symm := ⟨by rintro (i | j) (k | m) h <;> exact h⟩
  loopless := ⟨by rintro (i | j) <;> exact id⟩

instance : DecidableRel F.Adj := fun u v => by cases u <;> cases v <;> dsimp [F] <;> infer_instance

@[simp] theorem F_adj_inl_inr (i : Fin 7) (j : Fin 8) :
    F.Adj (.inl i) (.inr j) ↔ i ∈ FPoints j := Iff.rfl

@[simp] theorem F_adj_inr_inl (j : Fin 8) (i : Fin 7) :
    F.Adj (.inr j) (.inl i) ↔ i ∈ FPoints j := Iff.rfl

@[simp] theorem F_not_adj_inl (i k : Fin 7) : ¬ F.Adj (.inl i) (.inl k) := id
@[simp] theorem F_not_adj_inr (j m : Fin 8) : ¬ F.Adj (.inr j) (.inr m) := id

theorem F_isBipartite : F.IsBipartite := by
  refine ⟨Coloring.mk (Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1)) ?_⟩
  rintro (i | j) (k | m) h <;> first | exact False.elim h | exact zero_ne_one | exact one_ne_zero

theorem F_card_edges : F.edgeFinset.card = 22 := by decide

variable {V : Type*} {G : SimpleGraph V}

/-- Supply distinct labels for the two shores, and check only the incidences
in the table (in one orientation). -/
def F.copyOfRoles (pt : Fin 7 → V) (ln : Fin 8 → V)
    (hd : (List.ofFn pt ++ List.ofFn ln).Nodup)
    (edges : ∀ j, ∀ i ∈ FPoints j, G.Adj (pt i) (ln j)) : F.Copy G where
  toHom := ⟨Sum.elim pt ln, by
    rintro (i | j) (k | m) h
    · exact False.elim h
    · exact edges m i h
    · exact (edges j k h).symm
    · exact False.elim h⟩
  injective' := by
    obtain ⟨hp, hl, hpl⟩ := List.nodup_append.mp hd
    exact (List.nodup_ofFn.mp hp).sumElim (List.nodup_ofFn.mp hl)
      (fun i j => hpl _ (List.mem_ofFn.mpr ⟨i, rfl⟩) _ (List.mem_ofFn.mpr ⟨j, rfl⟩))

variable [DecidableEq V]

/-- The incidence and separation data for a partial Latin chart. We allow
arbitrary finite pencils `R,C,D` and cells `P`; the host need not be bipartite
or even finite. The three injectivity fields are properness of the table. -/
structure PlaneChart (G : SimpleGraph V) (l x y z : V) (R C D P : Finset V) where
  row : P → R
  col : P → C
  sym : P → D
  roots_nodup : [l, x, y, z].Nodup
  roots_out : Disjoint ({l, x, y, z} : Finset V) (P ∪ (R ∪ C ∪ D))
  points_out : Disjoint P (R ∪ C ∪ D)
  disj_RC : Disjoint R C
  disj_RD : Disjoint R D
  disj_CD : Disjoint C D
  adj_lx : G.Adj l x
  adj_ly : G.Adj l y
  adj_lz : G.Adj l z
  adj_xR : ∀ r : R, G.Adj x r
  adj_yC : ∀ c : C, G.Adj y c
  adj_zD : ∀ d : D, G.Adj z d
  adj_row : ∀ p : P, G.Adj (p : V) (row p)
  adj_col : ∀ p : P, G.Adj (p : V) (col p)
  adj_sym : ∀ p : P, G.Adj (p : V) (sym p)
  inj_rc : Injective fun p => (row p, col p)
  inj_rs : Injective fun p => (row p, sym p)
  inj_cs : Injective fun p => (col p, sym p)

omit [DecidableEq V] in
/-- For constructing a chart: a pair of coordinates in disjoint pencils
determines its cell under the off-diagonal codegree bound. -/
theorem coordPair_injective_of_codegree [Fintype V] [DecidableRel G.Adj]
    (hc : ∀ ⦃v w : V⦄, v ≠ w → Fintype.card (G.commonNeighbors v w) ≤ 1)
    {U W P : Finset V} (hUW : Disjoint U W) (u : P → U) (w : P → W)
    (hu : ∀ p : P, G.Adj (p : V) (u p)) (hw : ∀ p : P, G.Adj (p : V) (w p)) :
    Injective fun p => (u p, w p) := by
  intro a b hab
  have he₁ : u a = u b := congrArg Prod.fst hab
  have he₂ : w a = w b := congrArg Prod.snd hab
  have hne : (u a : V) ≠ (w a : V) := fun h =>
    disjoint_left.mp hUW (u a).property (h ▸ (w a).property)
  have : Subsingleton (G.commonNeighbors (u a) (w a)) :=
    Fintype.card_le_one_iff_subsingleton.mp (hc hne)
  let a' : G.commonNeighbors (u a) (w a) := ⟨a, (hu a).symm, (hw a).symm⟩
  let b' : G.commonNeighbors (u a) (w a) := ⟨b, he₁ ▸ (hu b).symm, he₂ ▸ (hw b).symm⟩
  exact Subtype.ext <| congrArg (fun v : G.commonNeighbors (u a) (w a) => (v : V))
    (Subsingleton.elim a' b')

namespace PlaneChart

variable {l x y z : V} {R C D P : Finset V} (A : PlaneChart G l x y z R C D P)

/-- The positions of four cells, in the order `00,01,10,11`. -/
structure Rectangle (a b c d : P) : Prop where
  row₀ : A.row a = A.row b
  row₁ : A.row c = A.row d
  col₀ : A.col a = A.col c
  col₁ : A.col b = A.col d
  rows_ne : A.row a ≠ A.row c
  cols_ne : A.col a ≠ A.col b

/-- A list of already separated labels, all in one pencil or region. -/
private structure Block (s : Finset V) (xs : List V) : Prop where
  nodup : xs.Nodup
  inside : ∀ v ∈ xs, v ∈ s

omit [DecidableEq V] in
private theorem Block.ofSubtype {s : Finset V} {xs : List s} (h : xs.Nodup) :
    Block s (xs.map Subtype.val) :=
  ⟨h.map Subtype.val_injective, fun _ hv => by
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hv
    exact v.property⟩

private theorem Block.append {s t : Finset V} {xs ys : List V}
    (a : Block s xs) (b : Block t ys) (hst : Disjoint s t) : Block (s ∪ t) (xs ++ ys) where
  nodup := List.nodup_append.mpr ⟨a.nodup, b.nodup, fun v hv w hw h =>
    disjoint_left.mp hst (a.inside v hv) (h ▸ b.inside w hw)⟩
  inside _ h := mem_union.mpr ((List.mem_append.mp h).imp (a.inside _) (b.inside _))

private def rectPts (a b c d : P) : Fin 7 → V := ![x, y, z, ↑a, ↑b, ↑c, ↑d]

private def rectLines (a b c : P) : Fin 8 → V :=
  ![l, ↑(A.row a), ↑(A.row c), ↑(A.col a), ↑(A.col b), ↑(A.sym a), ↑(A.sym b), ↑(A.sym c)]

private theorem labels_nodup {a b c d : P} (q : A.Rectangle a b c d) (hst : A.sym b ≠ A.sym c) :
    (List.ofFn (rectPts (x := x) (y := y) (z := z) a b c d) ++
     List.ofFn (rectLines A a b c)).Nodup := by
  have hab : a ≠ b := fun h => q.cols_ne (congrArg A.col h)
  have hac : a ≠ c := fun h => q.rows_ne (congrArg A.row h)
  have had : a ≠ d := fun h => q.rows_ne ((congrArg A.row h).trans q.row₁.symm)
  have hbc : b ≠ c := fun h => q.rows_ne (q.row₀.trans (congrArg A.row h))
  have hbd : b ≠ d := fun h => q.rows_ne (q.row₀.trans ((congrArg A.row h).trans q.row₁.symm))
  have hcd : c ≠ d := fun h => q.cols_ne (q.col₀.trans ((congrArg A.col h).trans q.col₁.symm))
  -- The diagonal symbol cannot equal either tail symbol: use row-symbol and
  -- column-symbol injectivity, respectively. Their mutual inequality is `hst`.
  have hsab : A.sym a ≠ A.sym b := fun h => hab (A.inj_rs (Prod.ext q.row₀ h))
  have hsac : A.sym a ≠ A.sym c := fun h => hac (A.inj_cs (Prod.ext q.col₀ h))
  have points := Block.ofSubtype (xs := [a, b, c, d]) (by simp [hab, hac, had, hbc, hbd, hcd])
  have rows := Block.ofSubtype (xs := [A.row a, A.row c]) (by simp [q.rows_ne])
  have cols := Block.ofSubtype (xs := [A.col a, A.col b]) (by simp [q.cols_ne])
  have syms := Block.ofSubtype (xs := [A.sym a, A.sym b, A.sym c]) (by simp [hsab, hsac, hst])
  have roots : Block ({l, x, y, z} : Finset V) [l, x, y, z] :=
    ⟨A.roots_nodup, by simp⟩
  have lines := (rows.append cols A.disj_RC).append syms
    (disjoint_union_left.mpr ⟨A.disj_RD, A.disj_CD⟩)
  have allLabels := roots.append (points.append lines A.points_out) A.roots_out
  -- Move `l` from the root block to the front of the line shore.
  exact (List.nodup_middle (l₁ := [x, y, z, ↑a, ↑b, ↑c, ↑d]) (a := l)).mpr allLabels.nodup

private theorem labels_adj {a b c d : P} (q : A.Rectangle a b c d) (hd : A.sym a = A.sym d) :
    ∀ j, ∀ i ∈ FPoints j, G.Adj (rectPts (x := x) (y := y) (z := z) a b c d i)
                                  (rectLines A a b c j) := by
  have hbR : G.Adj (b : V) (A.row a) := q.row₀ ▸ A.adj_row b
  have hdR : G.Adj (d : V) (A.row c) := q.row₁ ▸ A.adj_row d
  have hcC : G.Adj (c : V) (A.col a) := q.col₀ ▸ A.adj_col c
  have hdC : G.Adj (d : V) (A.col b) := q.col₁ ▸ A.adj_col d
  have hdD : G.Adj (d : V) (A.sym a) := hd ▸ A.adj_sym d
  intro j
  fin_cases j <;> simp [FPoints, rectPts, rectLines, A.adj_lx.symm, A.adj_ly.symm, A.adj_lz.symm,
    A.adj_xR, A.adj_yC, A.adj_zD, A.adj_row, A.adj_col, A.adj_sym, hbR, hdR, hcC, hdC, hdD]

/-- A violating rectangle gives an actual injective copy. The two off-diagonal
symbols label distinct line vertices `S` and `T`; the shared diagonal labels `D`. -/
def copyOfBadRect {a b c d : P} (q : A.Rectangle a b c d)
    (hdiag : A.sym a = A.sym d) (htails : A.sym b ≠ A.sym c) : F.Copy G :=
  F.copyOfRoles (rectPts (x := x) (y := y) (z := z) a b c d) (rectLines A a b c)
    (labels_nodup A q htails) (labels_adj A q hdiag)

@[simp] theorem copyOfBadRect_inl {a b c d : P} (q : A.Rectangle a b c d)
    (hd : A.sym a = A.sym d) (ht : A.sym b ≠ A.sym c) (i : Fin 7) :
    A.copyOfBadRect q hd ht (.inl i) = ![x, y, z, ↑a, ↑b, ↑c, ↑d] i := rfl

@[simp] theorem copyOfBadRect_inr {a b c d : P} (q : A.Rectangle a b c d)
    (hd : A.sym a = A.sym d) (ht : A.sym b ≠ A.sym c) (j : Fin 8) :
    A.copyOfBadRect q hd ht (.inr j) =
      ![l, ↑(A.row a), ↑(A.row c), ↑(A.col a), ↑(A.col b), ↑(A.sym a), ↑(A.sym b), ↑(A.sym c)] j := rfl

end PlaneChart

variable {l x y z : V} {R C D P : Finset V} (A : PlaneChart G l x y z R C D P)

/-- In an `F`-free graph, a repeated symbol on the `00,11` diagonal of a
filled rectangle forces a repeated symbol on the `01,10` diagonal. -/
theorem not_rect (hf : F.Free G) {a b c d : P}
    (hr0 : A.row a = A.row b) (hr1 : A.row c = A.row d)
    (hc0 : A.col a = A.col c) (hc1 : A.col b = A.col d)
    (hr : A.row a ≠ A.row c) (hc : A.col a ≠ A.col b)
    (hd : A.sym a = A.sym d) : A.sym b = A.sym c := by
  by_contra ht
  exact hf ⟨A.copyOfBadRect ⟨hr0, hr1, hc0, hc1, hr, hc⟩ hd ht⟩

/-- Version of `not_rect` that also handles coinciding row or column indices,
using uniqueness of a cell at a specified row and column. -/
theorem not_rect_any (hf : F.Free G) {a b c d : P}
    (hr0 : A.row a = A.row b) (hr1 : A.row c = A.row d)
    (hc0 : A.col a = A.col c) (hc1 : A.col b = A.col d)
    (hd : A.sym a = A.sym d) : A.sym b = A.sym c := by
  by_cases hr : A.row a = A.row c
  · have hac : a = c := A.inj_rc (Prod.ext hr hc0)
    have hbd : b = d := A.inj_rc (Prod.ext (hr0.symm.trans (hr.trans hr1)) hc1)
    simpa only [← hac, ← hbd] using hd.symm
  by_cases hc : A.col a = A.col b
  · have hab : a = b := A.inj_rc (Prod.ext hr0 hc)
    have hcd : c = d := A.inj_rc (Prod.ext hr1 (hc0.symm.trans (hc.trans hc1)))
    simpa only [← hab, ← hcd] using hd
  exact not_rect A hf hr0 hr1 hc0 hc1 hr hc hd

end Mid713
