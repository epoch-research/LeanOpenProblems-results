import Submission.Proof713.Guard713

/-! # A finite alias gadget for two-sheet polarity graphs

`H` is an ordinary (not induced) forbidden subgraph on 28 point roles and 58 line roles.
Its flags are listed in `pointsOn`; the 8 macro rows use the same order as `Binary.table`.
-/

open SimpleGraph Finset Fintype Function

namespace Erdos713.Alias

/-- Index order `X,Y,Z,A,B,C,E`. -/
abbrev I := Fin 7

inductive Point
  | a : I → Point
  | x : I → Point
  | y : I → Point
  | b : I → Point
  deriving DecidableEq, Fintype

inductive Line
  | w : I → Line
  | s : I → Line
  | t : I → Line
  | r : I → Fin 2 → Line
  | u : I → Line
  | row : Fin 8 → Fin 2 → Line
  deriving DecidableEq, Fintype

abbrev Vertex := Point ⊕ Line
abbrev pt (p : Point) : Vertex := .inl p
abbrev ln (l : Line) : Vertex := .inr l

/-- `row j 0` is the main line, `row j 1` its distinct pin. Both contain `a (anchor j)`
and `x (parent j)`; for rows 6 and 7 these are their only two flags. -/
def anchor : Fin 8 → I := ![2,4,0,3,1,6,4,5]

def parent : Fin 8 → I := ![0,3,5,1,6,2,2,2]

/-- The extra `x` role on the six main triple lines. -/
def child : Fin 8 → Option I := ![some 1,some 0,some 6,some 5,some 4,some 3,none,none]

/-- From root to leaf the path runs `Z,A,X,Y,C,E,B`. -/
def pathAt : Fin 7 → I := ![2,3,0,1,5,6,4]

def pathRow : Fin 6 → Fin 8 := ![5,1,0,3,2,4]

theorem path_spec : ∀ e : Fin 6,
    parent (pathRow e) = pathAt e.castSucc ∧ child (pathRow e) = some (pathAt e.succ) ∧
    anchor (pathRow e) = (![6,4,2,3,0,1] : Fin 6 → I) e := by decide

theorem anchor_ne_parent : ∀ j, anchor j ≠ parent j := by decide

theorem mem_table_iff : ∀ i j, i ∈ Binary.table j ↔
    i = anchor j ∨ i = parent j ∨ child j = some i := by decide

/-- All mandatory incidences, with no restrictions on additional edges in a host. -/
def pointsOn : Line → Finset Point
  | .w i => {.a i, .x i, .y i}
  | .s i => {.a i, .x i}
  | .t i => {.a i, .y i}
  | .r i _ => {.a i, .b i}
  | .u i => {.y i, .b i}
  | .row j d => insert (.a (anchor j)) <| insert (.x (parent j)) <|
      if d = 0 then (child j).toFinset.image Point.x else ∅

def flag (p : Point) (l : Line) : Prop := p ∈ pointsOn l

instance (p : Point) (l : Line) : Decidable (flag p l) :=
  inferInstanceAs (Decidable (p ∈ pointsOn l))

@[simp] theorem flag_w (p : Point) (i : I) : flag p (.w i) ↔ p = .a i ∨ p = .x i ∨ p = .y i := by
  simp [flag, pointsOn]

@[simp] theorem flag_s (p : Point) (i : I) : flag p (.s i) ↔ p = .a i ∨ p = .x i := by
  simp [flag, pointsOn]

@[simp] theorem flag_t (p : Point) (i : I) : flag p (.t i) ↔ p = .a i ∨ p = .y i := by
  simp [flag, pointsOn]

@[simp] theorem flag_r (p : Point) (i : I) (d : Fin 2) : flag p (.r i d) ↔ p = .a i ∨ p = .b i := by
  simp [flag, pointsOn]

@[simp] theorem flag_u (p : Point) (i : I) : flag p (.u i) ↔ p = .y i ∨ p = .b i := by
  simp [flag, pointsOn]

@[simp] theorem flag_row (p : Point) (j : Fin 8) (d : Fin 2) : flag p (.row j d) ↔
    p = .a (anchor j) ∨ p = .x (parent j) ∨ d = 0 ∧ ∃ i, child j = some i ∧ p = .x i := by
  cases h : child j <;> by_cases hd : d = 0 <;> simp [flag, pointsOn, hd, h]

def H : SimpleGraph Vertex where
  Adj
    | .inl p, .inr l | .inr l, .inl p => flag p l
    | _, _ => False
  symm := ⟨by rintro (p|l) (q|k) h <;> exact h⟩
  loopless := ⟨by rintro (p|l) h <;> exact h⟩

instance : DecidableRel H.Adj := by
  rintro (p|l) (q|k) <;> unfold H <;> dsimp <;> infer_instance

@[simp] theorem adj_pt_ln (p : Point) (l : Line) : H.Adj (pt p) (ln l) ↔ flag p l := Iff.rfl
@[simp] theorem adj_ln_pt (l : Line) (p : Point) : H.Adj (ln l) (pt p) ↔ flag p l := Iff.rfl
@[simp] theorem not_adj_pt_pt (p q : Point) : ¬ H.Adj (pt p) (pt q) := id
@[simp] theorem not_adj_ln_ln (l k : Line) : ¬ H.Adj (ln l) (ln k) := id

/-- To exhibit a copy one need only assign the two sets of roles disjointly and check the flags. -/
def copyOfFlags {V : Type*} {G : SimpleGraph V} (P : Point → V) (L : Line → V)
    (hP : Injective P) (hL : Injective L) (hPL : ∀ p l, P p ≠ L l)
    (h : ∀ p l, flag p l → G.Adj (P p) (L l)) : H.Copy G where
  toHom := ⟨Sum.elim P L, by
    rintro (p|l) (q|k) ha
    · exact ha.elim
    · exact h p k ha
    · exact (h q l ha).symm
    · exact ha.elim⟩
  injective' := Sum.elim_injective.mpr ⟨hP, hL, hPL⟩

@[simp] theorem card_point : Fintype.card Point = 28 := by decide
@[simp] theorem card_line : Fintype.card Line = 58 := by decide
@[simp] theorem card_vertex : Fintype.card Vertex = 86 := by rw [Fintype.card_sum, card_point, card_line]

def pointSide : Finset Vertex := univ.map .inl
def lineSide : Finset Vertex := univ.map .inr

theorem bipartiteWith : H.IsBipartiteWith pointSide lineSide where
  disjoint := Finset.disjoint_coe.mpr (disjoint_map_inl_map_inr _ _)
  mem_of_adj := by
    rintro (p|l) (q|k) ha
    · exact ha.elim
    · exact Or.inl ⟨by simp [pointSide], by simp [lineSide]⟩
    · exact Or.inr ⟨by simp [lineSide], by simp [pointSide]⟩
    · exact ha.elim

theorem bipartite : H.IsBipartite := bipartiteWith.isBipartite

/-- A line has exactly the degree listed in the incidence table. -/
theorem degree_line (l : Line) : H.degree (ln l) = (pointsOn l).card := by
  have eq : H.neighborFinset (ln l) = (pointsOn l).map .inl := by
    ext v
    rw [H.mem_neighborFinset]
    rcases v with p|k <;> simp [H, flag, ln, mem_map]
  rw [←card_neighborFinset_eq_degree, eq, card_map]

/-- There are 91 local flags and 38 macro flags. -/
theorem card_edges : H.edgeFinset.card = 129 := by
  rw [←SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' bipartiteWith, lineSide, sum_map]
  change (∑ l : Line, H.degree (ln l)) = 129
  simp_rw [degree_line]
  decide

theorem two_edges : 2 ≤ H.edgeFinset.card := by rw [card_edges]; decide

noncomputable section
/-- A representative literally on `Fin 86`, as needed in Problem 713(i). -/
def HFin : SimpleGraph (Fin 86) := H.map (Fintype.equivFinOfCardEq card_vertex)

def isoFin : H ≃g HFin := SimpleGraph.Iso.map _ _

theorem bipartite_fin : HFin.IsBipartite := bipartite.map (Fintype.equivFinOfCardEq card_vertex).toEmbedding

open scoped Classical in
theorem card_edges_fin : HFin.edgeFinset.card = 129 := isoFin.card_edgeFinset_eq.symm.trans card_edges

open scoped Classical in
theorem two_edges_fin : 2 ≤ HFin.edgeFinset.card := by rw [card_edges_fin]; decide

theorem extremal_fin (n : ℕ) : extremalNumber n HFin = extremalNumber n H :=
  extremalNumber_congr_right isoFin.symm
end

/- Projection from two sheets

The combinatorial argument only needs a base simple graph in which two distinct vertices have
at most one common neighbor. In particular, it does not assume that a copy respects parts in
the host. `projectCopy` recovers an ordinary copy of the split-Fano graph on the base vertices.
-/

/-- The two independent sheets above each vertex, with every edge a complete block. -/
abbrev double {V : Type*} (G : SimpleGraph V) : SimpleGraph (V × Fin 2) := G.comap Prod.fst

/-- Two distinct vertices of the base have at most one common neighbor. -/
def UniqueJoin {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃p q l k : V⦄, p ≠ q → G.Adj p l → G.Adj q l → G.Adj p k → G.Adj q k → l = k

/-- Once distinct roles occupy both sheets, a third role cannot project to their common base. -/
theorem third_ne {S V : Type*} {f : S → V × Fin 2} (hf : Injective f) {u v w : S}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (h : (f u).1 = (f v).1) : (f u).1 ≠ (f w).1 := by
  intro h'
  have a : (f u).2 ≠ (f v).2 := fun e ↦ huv (hf (Prod.ext h e))
  have b : (f u).2 ≠ (f w).2 := fun e ↦ huw (hf (Prod.ext h' e))
  have c : (f v).2 ≠ (f w).2 := fun e ↦ hvw (hf (Prod.ext (h.symm.trans h') e))
  have seats : ∀ i j k : Fin 2, i ≠ j → i ≠ k → j = k := by decide
  exact c (seats _ _ _ a b)

section Projection
variable {V : Type*} {G : SimpleGraph V} (e : H.Copy (double G))

abbrev pointBase (p : Point) : V := (e (pt p)).1
abbrev lineBase (l : Line) : V := (e (ln l)).1

theorem projectFlag {p : Point} {l : Line} (h : flag p l) : G.Adj (pointBase e p) (lineBase e l) :=
  e.toHom.map_adj (show H.Adj (pt p) (ln l) from h)

private theorem third_point {p q z : Point} (hpq : p ≠ q) (hpz : p ≠ z) (hqz : q ≠ z)
    (h : pointBase e p = pointBase e q) : pointBase e p ≠ pointBase e z :=
  third_ne (f := fun p ↦ e (pt p)) (e.injective.comp Sum.inl_injective) hpq hpz hqz h

private theorem third_line {l k t : Line} (hlk : l ≠ k) (hlt : l ≠ t) (hkt : k ≠ t)
    (h : lineBase e l = lineBase e k) : lineBase e l ≠ lineBase e t :=
  third_ne (f := fun l ↦ e (ln l)) (e.injective.comp Sum.inr_injective) hlk hlt hkt h

private theorem same_join (hg : UniqueJoin G) {p q : Point} {l k : Line}
    (hpq : pointBase e p ≠ pointBase e q) (hpl : flag p l) (hql : flag q l)
    (hpk : flag p k) (hqk : flag q k) : lineBase e l = lineBase e k :=
  hg hpq (projectFlag e hpl) (projectFlag e hql) (projectFlag e hpk) (projectFlag e hqk)

/-- The two pins on `a,b` and the line on `y,b` rule out the identification `a=y`. -/
theorem socket_y_ne (hg : UniqueJoin G) (i : I) : pointBase e (.a i) ≠ pointBase e (.y i) := by
  intro hay
  have hab : pointBase e (.a i) ≠ pointBase e (.b i) :=
    third_point e (by simp) (by simp) (by simp) hay
  have hr : lineBase e (.r i 0) = lineBase e (.r i 1) :=
    same_join e hg hab (by simp) (by simp) (by simp) (by simp)
  have hau : G.Adj (pointBase e (.a i)) (lineBase e (.u i)) := by
    rw [hay]; exact projectFlag e (by simp)
  have hu : lineBase e (.r i 0) = lineBase e (.u i) :=
    hg hab (projectFlag e (by simp)) (projectFlag e (by simp)) hau (projectFlag e (by simp))
  exact third_line e (by simp) (by simp) (by simp) hr hu

/-- If `a` and `x` also had distinct bases, `w=s` on their join and `w=t` on the join of
`a,y`, placing three distinct line roles in the same fiber. -/
theorem alias_eq (hg : UniqueJoin G) (i : I) : pointBase e (.a i) = pointBase e (.x i) := by
  by_contra hax
  have hs : lineBase e (.w i) = lineBase e (.s i) :=
    same_join e hg hax (by simp) (by simp) (by simp) (by simp)
  have ht : lineBase e (.w i) = lineBase e (.t i) :=
    same_join e hg (socket_y_ne e hg i) (by simp) (by simp) (by simp) (by simp)
  exact third_line e (by simp) (by simp) (by simp) hs ht

theorem anchors_injective (hg : UniqueJoin G) : Injective (fun i ↦ pointBase e (.a i)) := by
  intro i j h
  by_contra hij
  exact third_point e (by simp) (by simp [hij]) (by simp) (alias_eq e hg i) h

/-- A row and its pin join its projected anchor and parent: these are distinct points. -/
theorem row_duplicate_eq (hg : UniqueJoin G) (j : Fin 8) :
    lineBase e (.row j 0) = lineBase e (.row j 1) := by
  have h : pointBase e (.a (anchor j)) ≠ pointBase e (.x (parent j)) := by
    rw [←alias_eq e hg (parent j)]
    exact (anchors_injective e hg).ne (anchor_ne_parent j)
  exact same_join e hg h (by simp) (by simp) (by simp) (by simp)

theorem rows_injective (hg : UniqueJoin G) : Injective (fun j ↦ lineBase e (.row j 0)) := by
  intro i j h
  by_contra hij
  exact third_line e (by simp) (by simp [hij]) (by simp) (row_duplicate_eq e hg i) h

theorem point_ne_row (hg : UniqueJoin G) (i : I) (j : Fin 8) :
    pointBase e (.a i) ≠ lineBase e (.row j 0) :=
  third_ne (f := e) e.injective (u := pt (.a i)) (v := pt (.x i)) (w := ln (.row j 0))
    (by simp [pt]) (by simp [pt, ln]) (by simp [pt, ln]) (alias_eq e hg i)

theorem projected_flag (hg : UniqueJoin G) (i : I) (j : Fin 8) (h : i ∈ Binary.table j) :
    G.Adj (pointBase e (.a i)) (lineBase e (.row j 0)) := by
  rcases (mem_table_iff i j).mp h with ha | hp | hc
  · subst i; exact projectFlag e (by simp)
  · rw [alias_eq e hg i, hp]; exact projectFlag e (by simp)
  · rw [alias_eq e hg i]; exact projectFlag e (by simp [hc])

/-- An ordinary copy of `H` in the full double of a unique-join graph projects to an
ordinary, jointly injective copy of the split-Fano template `D`. -/
def projectCopy (hg : UniqueJoin G) (e : H.Copy (double G)) : Binary.D.Copy G where
  toHom := ⟨Sum.elim (fun i ↦ pointBase e (.a i)) (fun j ↦ lineBase e (.row j 0)), by
    rintro (p|l) (q|k) h
    · exact h.elim
    · exact projected_flag e hg p k h
    · exact (projected_flag e hg q l h).symm
    · exact h.elim⟩
  injective' := Sum.elim_injective.mpr ⟨anchors_injective e hg, rows_injective e hg, point_ne_row e hg⟩

end Projection

/-- In particular the independent two-sheet blowup of a binary polarity graph contains no `H`. -/
theorem polarity_free {F : Type*} [Field F] [CharP F 2] : H.Free (Binary.blow F 2) := by
  rintro ⟨e⟩
  have hg : UniqueJoin (Binary.polarity F) := fun _ _ _ _ h h₁ h₂ h₃ h₄ ↦
    Binary.neighbor_unique h h₁ h₂ h₃ h₄
  exact Binary.free (F := F) ⟨projectCopy hg e⟩

/-- The degree-count lower bound over any finite binary field. -/
theorem field_lower (F : Type*) [Field F] [CharP F 2] [Fintype F] :
    let n := Fintype.card ((F × F) × Fin 2)
    n * 2 * (Fintype.card F - 1) ≤ 2 * extremalNumber n H := by
  classical
  dsimp only
  apply le_trans _ (Nat.mul_le_mul_left 2 (card_edgeFinset_le_extremalNumber (polarity_free (F := F))))
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  calc
    _ = ∑ _ : (F × F) × Fin 2, (Fintype.card F - 1) * 2 := by
      simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun a _ ↦ Binary.blow_lower a

/-- Exact even-power subsequence for `H`: use the two-sheet graph on `2 * (2^k)^2` vertices.
The case `k=0` is also true, with zero left side. -/
theorem lower (k : ℕ) :
    let n := 2 * 4^k
    n * 2 * (2^k - 1) ≤ 2 * extremalNumber n H := by
  by_cases hk : k = 0
  · subst k; simp
  classical
  let K := GaloisField 2 k
  let : Fintype K := Fintype.ofFinite K
  have hq : Fintype.card K = 2^k := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card _ _ hk
  have hn : Fintype.card ((K × K) × Fin 2) = 2 * 4^k := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, hq, ←mul_pow]
    exact Nat.mul_comm _ _
  simpa only [hn, hq] using field_lower K

/-- The same extremal lower bound for the eligible graph on `Fin 86`. -/
theorem lower_fin (k : ℕ) :
    let n := 2 * 4^k
    n * 2 * (2^k - 1) ≤ 2 * extremalNumber n HFin := by
  simpa only [extremal_fin] using lower k

end Erdos713.Alias
