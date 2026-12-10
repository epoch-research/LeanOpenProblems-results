import Submission.Polarity713

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# A partial Latin rectangle from a fixed pencil

The three axes of `Erdos713.LatinExtract.Pencil` stand for the neighbors `A,B,C`
through a vertex `o`. `ray i` is `N(line i) \ {o}`; `part i` also deletes the
three line vertices. The types `X`, `Y`, `Z` are these parts for the row, column,
and symbol axes, respectively. No identification or padding of the types is needed.

A `Clean` vertex avoids `o`, `N(o)` and all three line neighborhoods, and has a
common neighbor with each line. These conditions already exclude the lines and the
parts. `meet` gives its three intersections; `Entry` is the relation of resulting
triples and `cell` its option-valued presentation. Under `Erdos713.CodegUnique G`,
`row_inj` and `col_inj` give the partial Latin laws, and `card_filled` counts actual
filled **positions**, not triples with multiplicity. Under `Polarity.H.Free G`,
`rectangle` gives the equal-off-diagonals rule: a violation would give the injective
copy constructed by `copy_of_bad_rectangle`.
-/

namespace Erdos713

variable {V : Type*}

/-- Distinct vertices have at most one common neighbor. The four incidence
hypotheses are grouped by common neighbor (`p`, then `q`). -/
def CodegUnique (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ∀ ⦃p q : V⦄,
    G.Adj u p → G.Adj v p → G.Adj u q → G.Adj v q → p = q

namespace LatinExtract

open Finset
open scoped Classical

noncomputable section

/-- Indices for the three lines through the center. -/
inductive Axis where
  | row | col | symbol
  deriving DecidableEq

instance : Fintype Axis := ⟨{.row, .col, .symbol}, by rintro ⟨⟩ <;> decide⟩

/-- A center and three distinct, ordered neighboring vertices. -/
structure Pencil (G : SimpleGraph V) where
  o : V
  line : Axis ↪ V
  through : ∀ i, G.Adj o (line i)

namespace Pencil

variable {G : SimpleGraph V}

/-- Build the indexed pencil from three named distinct neighbors. -/
def ofNeighbors (o A B C : V) (hoA : G.Adj o A) (hoB : G.Adj o B) (hoC : G.Adj o C)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) : Pencil G := by
  let f : Axis → V | .row => A | .col => B | .symbol => C
  refine ⟨o, ⟨f, ?_⟩, ?_⟩
  · rintro i j he
    cases i <;> cases j <;> simp_all [f]
  · rintro ⟨⟩ <;> assumption

variable (P : Pencil G)

/-- Untrimmed coordinate set on one pencil line: all its neighbors other than `o`. -/
def ray (i : Axis) : Set V := {x | G.Adj (P.line i) x ∧ x ≠ P.o}

/-- Trim just the three anchor lines, to separate point and line roles even in a graph
with triangles. -/
def part (i : Axis) : Set V := {x | x ∈ P.ray i ∧ ∀ j, x ≠ P.line j}

abbrev Part (i : Axis) := ↥(P.part i)
abbrev X := P.Part .row
abbrev Y := P.Part .col
abbrev Z := P.Part .symbol

/-- Distinct line neighborhoods already share the center, so deleting just the
center makes the rays disjoint. -/
theorem ray_disjoint (hU : CodegUnique G) {i j : Axis} (hij : i ≠ j) :
    Disjoint (P.ray i) (P.ray j) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  exact hi.2 (hU (P.line.injective.ne hij) hi.1 hj.1 (P.through i).symm (P.through j).symm)

theorem part_disjoint (hU : CodegUnique G) {i j : Axis} (hij : i ≠ j) :
    Disjoint (P.part i) (P.part j) :=
  (P.ray_disjoint hU hij).mono (fun _ hx => hx.1) (fun _ hy => hy.1)

theorem part_ne (hU : CodegUnique G) {i j : Axis} (hij : i ≠ j)
    (x : P.Part i) (y : P.Part j) : (x : V) ≠ (y : V) := by
  intro e
  exact Set.disjoint_left.mp (P.part_disjoint hU hij) x.property (e ▸ y.property)

/-- Exclusions are on the transversal itself. Its common neighbors are *not*
assumed a priori to lie in the trimmed parts. -/
structure IsClean (l : V) : Prop where
  ne_origin : l ≠ P.o
  miss_origin : ¬ G.Adj P.o l
  miss_line : ∀ i, ¬ G.Adj (P.line i) l
  common : ∀ i, ∃ x, G.Adj (P.line i) x ∧ G.Adj l x

abbrev Clean := {l : V // P.IsClean l}

theorem clean_ne_line (l : P.Clean) (i : Axis) : (l : V) ≠ P.line i := by
  intro e
  exact l.property.miss_origin (e ▸ P.through i)

theorem clean_ne_part (l : P.Clean) {i : Axis} (x : P.Part i) : (l : V) ≠ (x : V) := by
  intro e
  exact l.property.miss_line i (e ▸ x.property.1.1)

/-- Every intersection with a clean transversal survives both deletions from the ray. -/
theorem mem_part_of_common (l : P.Clean) {i : Axis} {x : V}
    (hx : G.Adj (P.line i) x) (hl : G.Adj (l : V) x) : x ∈ P.part i := by
  refine ⟨⟨hx, ?_⟩, ?_⟩
  · rintro rfl
    exact l.property.miss_origin hl.symm
  · rintro j rfl
    exact l.property.miss_line j hl.symm

theorem exists_meet (l : P.Clean) (i : Axis) : ∃ x : P.Part i, G.Adj (l : V) (x : V) := by
  obtain ⟨x, hx, hl⟩ := l.property.common i
  exact ⟨⟨x, P.mem_part_of_common l hx hl⟩, hl⟩

/-- The coordinate of a clean transversal on one axis (unique under `CodegUnique`). -/
def meet (l : P.Clean) (i : Axis) : P.Part i := (P.exists_meet l i).choose

theorem adj_meet (l : P.Clean) (i : Axis) : G.Adj (l : V) (P.meet l i : V) :=
  (P.exists_meet l i).choose_spec

/-- Uniqueness among all common neighbors in the ambient graph. -/
theorem meet_eq_of_common (hU : CodegUnique G) (l : P.Clean) {i : Axis} {x : V}
    (hx : G.Adj (P.line i) x) (hl : G.Adj (l : V) x) : (P.meet l i : V) = x :=
  hU (P.clean_ne_line l i) (P.adj_meet l i) (P.meet l i).property.1.1 hl hx

theorem meet_eq_iff (hU : CodegUnique G) (l : P.Clean) {i : Axis} (x : P.Part i) :
    P.meet l i = x ↔ G.Adj (l : V) (x : V) := by
  constructor
  · rintro rfl
    exact P.adj_meet l i
  · intro hx
    exact Subtype.ext (P.meet_eq_of_common hU l x.property.1.1 hx)

/-- Any two different coordinates determine the *transversal*, not just the third coordinate. -/
theorem clean_ext (hU : CodegUnique G) {i j : Axis} (hij : i ≠ j) {l m : P.Clean}
    (hi : P.meet l i = P.meet m i) (hj : P.meet l j = P.meet m j) : l = m := by
  apply Subtype.ext
  apply hU (P.part_ne hU hij (P.meet l i) (P.meet l j))
      (P.adj_meet l i).symm (P.adj_meet l j).symm
  · rw [hi]
    exact (P.adj_meet m i).symm
  · rw [hj]
    exact (P.adj_meet m j).symm

theorem meet_pair_injective (hU : CodegUnique G) {i j : Axis} (hij : i ≠ j) :
    Function.Injective (fun l : P.Clean => (P.meet l i, P.meet l j)) :=
  fun _ _ h => P.clean_ext hU hij (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The ternary relation obtained by reading off the three coordinates. -/
def Entry (x : P.X) (y : P.Y) (z : P.Z) : Prop :=
  ∃ l : P.Clean, P.meet l .row = x ∧ P.meet l .col = y ∧ P.meet l .symbol = z

/-- A choice-free geometric characterization of the relation. -/
theorem entry_iff_incident (hU : CodegUnique G) {x : P.X} {y : P.Y} {z : P.Z} :
    P.Entry x y z ↔ ∃ l : P.Clean,
      G.Adj (l : V) (x : V) ∧ G.Adj (l : V) (y : V) ∧ G.Adj (l : V) (z : V) := by
  simp only [Entry, P.meet_eq_iff hU]

theorem entry_functional (hU : CodegUnique G) {x : P.X} {y : P.Y} {a b : P.Z}
    (ha : P.Entry x y a) (hb : P.Entry x y b) : a = b := by
  obtain ⟨l, xl, yl, al⟩ := ha
  obtain ⟨m, xm, ym, bm⟩ := hb
  obtain rfl := P.clean_ext hU (by decide : Axis.row ≠ Axis.col)
    (xl.trans xm.symm) (yl.trans ym.symm)
  exact al.symm.trans bm

theorem entry_row_inj (hU : CodegUnique G) {x : P.X} {y y' : P.Y} {z : P.Z}
    (h : P.Entry x y z) (h' : P.Entry x y' z) : y = y' := by
  obtain ⟨l, xl, yl, zl⟩ := h
  obtain ⟨m, xm, ym, zm⟩ := h'
  obtain rfl := P.clean_ext hU (by decide : Axis.row ≠ Axis.symbol)
    (xl.trans xm.symm) (zl.trans zm.symm)
  exact yl.symm.trans ym

theorem entry_col_inj (hU : CodegUnique G) {x x' : P.X} {y : P.Y} {z : P.Z}
    (h : P.Entry x y z) (h' : P.Entry x' y z) : x = x' := by
  obtain ⟨l, xl, yl, zl⟩ := h
  obtain ⟨m, xm, ym, zm⟩ := h'
  obtain rfl := P.clean_ext hU (by decide : Axis.col ≠ Axis.symbol)
    (yl.trans ym.symm) (zl.trans zm.symm)
  exact xl.symm.trans xm

/-- The partial Latin cell, unpadded. -/
def cell (x : P.X) (y : P.Y) : Option P.Z :=
  if h : ∃ z, P.Entry x y z then some h.choose else none

theorem cell_eq_some_iff (hU : CodegUnique G) {x : P.X} {y : P.Y} {z : P.Z} :
    P.cell x y = some z ↔ P.Entry x y z := by
  unfold cell
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec, P.entry_functional hU h.choose_spec⟩
  next h => exact ⟨nofun, fun hz => (h ⟨z, hz⟩).elim⟩

theorem cell_meet (hU : CodegUnique G) (l : P.Clean) :
    P.cell (P.meet l .row) (P.meet l .col) = some (P.meet l .symbol) :=
  (P.cell_eq_some_iff hU).2 ⟨l, rfl, rfl, rfl⟩

theorem row_inj (hU : CodegUnique G) {x : P.X} {y y' : P.Y} {z : P.Z}
    (h : P.cell x y = some z) (h' : P.cell x y' = some z) : y = y' :=
  P.entry_row_inj hU ((P.cell_eq_some_iff hU).1 h) ((P.cell_eq_some_iff hU).1 h')

theorem col_inj (hU : CodegUnique G) {x x' : P.X} {y : P.Y} {z : P.Z}
    (h : P.cell x y = some z) (h' : P.cell x' y = some z) : x = x' :=
  P.entry_col_inj hU ((P.cell_eq_some_iff hU).1 h) ((P.cell_eq_some_iff hU).1 h')

section Count

variable [Fintype V]

/-- The vertex set to count on the graph side. -/
def cleanFinset : Finset V := univ.filter P.IsClean

@[simp] theorem mem_cleanFinset {l : V} : l ∈ P.cleanFinset ↔ P.IsClean l := by simp [cleanFinset]

/-- The filled row-column pairs, counting each position only once. -/
def filled : Finset (P.X × P.Y) := univ.filter fun xy => (P.cell xy.1 xy.2).isSome

@[simp] theorem mem_filled {x : P.X} {y : P.Y} : (x, y) ∈ P.filled ↔ ∃ z, P.cell x y = some z := by
  simp [filled, Option.isSome_iff_exists]

theorem filled_eq_image (hU : CodegUnique G) :
    P.filled = univ.image (fun l : P.Clean => (P.meet l .row, P.meet l .col)) := by
  ext ⟨x, y⟩
  simp only [mem_filled, mem_image, mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨l, hx, hy, _⟩ := (P.cell_eq_some_iff hU).1 hz
    exact ⟨l, hx, hy⟩
  · rintro ⟨l, rfl, rfl⟩
    exact ⟨_, P.cell_meet hU l⟩

/-- Exact count: the map from clean vertices to filled *positions* loses nothing. -/
theorem card_filled (hU : CodegUnique G) : P.filled.card = P.cleanFinset.card := by
  rw [P.filled_eq_image hU, card_image_of_injective _ (P.meet_pair_injective hU (by decide)), card_univ]
  exact Fintype.card_of_subtype P.cleanFinset fun _ => P.mem_cleanFinset

end Count

section Rectangle

open Polarity

/- Factor the map out of `H` through disjoint roles: a point is either the origin
or belongs to one specified part; a line is either an anchor or a clean vertex.
This checks the cross-role inequalities in the *ordinary* graph `G`, without any
bipartiteness assumption on it. -/
private abbrev PointRole := Option ((i : Axis) × P.Part i)
private abbrev LineRole := Axis ⊕ P.Clean

private def pointVertex : P.PointRole → V
  | none => P.o
  | some ⟨_, x⟩ => x

private def lineVertex : P.LineRole → V := Sum.elim P.line Subtype.val

private theorem roles_injective (hU : CodegUnique G) :
    Function.Injective (Sum.elim P.pointVertex P.lineVertex) := by
  apply Sum.elim_injective.2
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | ⟨i, x⟩) (_ | ⟨j, y⟩) h
    · rfl
    · exact (y.property.1.2 h.symm).elim
    · exact (x.property.1.2 h).elim
    · by_cases e : i = j
      · subst j
        obtain rfl : x = y := Subtype.ext h
        rfl
      · exact (P.part_ne hU e x y h).elim
  · exact Sum.elim_injective.2 ⟨P.line.injective, Subtype.val_injective,
      fun i l => (P.clean_ne_line l i).symm⟩
  · rintro (_ | ⟨i, x⟩) (j | l)
    · exact (P.through j).ne
    · exact l.property.ne_origin.symm
    · exact x.property.2 j
    · exact (P.clean_ne_part l x).symm

private def pointRole (x₁ x₂ : P.X) (y₁ y₂ : P.Y) (a b c : P.Z) : Point → P.PointRole
  | .o => none
  | .x1 => some ⟨.row, x₁⟩
  | .x2 => some ⟨.row, x₂⟩
  | .y1 => some ⟨.col, y₁⟩
  | .y2 => some ⟨.col, y₂⟩
  | .a => some ⟨.symbol, a⟩
  | .b => some ⟨.symbol, b⟩
  | .c => some ⟨.symbol, c⟩

private def lineRole (l₁₁ l₁₂ l₂₁ l₂₂ : P.Clean) : Line → P.LineRole
  | .A => .inl .row
  | .B => .inl .col
  | .C => .inl .symbol
  | .L11 => .inr l₁₁
  | .L12 => .inr l₁₂
  | .L21 => .inr l₂₁
  | .L22 => .inr l₂₂

private theorem pointRole_injective {x₁ x₂ : P.X} {y₁ y₂ : P.Y} {a b c : P.Z}
    (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (P.pointRole x₁ x₂ y₁ y₂ a b c) := by
  intro p q h
  cases p <;> cases q <;> simp_all [pointRole]

private theorem lineRole_injective {l₁₁ l₁₂ l₂₁ l₂₂ : P.Clean}
    (h₁₂ : l₁₁ ≠ l₁₂) (h₁₃ : l₁₁ ≠ l₂₁) (h₁₄ : l₁₁ ≠ l₂₂)
    (h₂₃ : l₁₂ ≠ l₂₁) (h₂₄ : l₁₂ ≠ l₂₂) (h₃₄ : l₂₁ ≠ l₂₂) :
    Function.Injective (P.lineRole l₁₁ l₁₂ l₂₁ l₂₂) := by
  intro l k h
  cases l <;> cases k <;> simp_all [lineRole]

/-- Failure of the diagonal implication gives a copy of the *specific* incidence
matrix `Polarity.H`. Distinct rows and columns need not be hypotheses. -/
theorem copy_of_bad_rectangle (hU : CodegUnique G) {x₁ x₂ : P.X} {y₁ y₂ : P.Y} {a b c : P.Z}
    (h11 : P.Entry x₁ y₁ a) (h12 : P.Entry x₁ y₂ b)
    (h21 : P.Entry x₂ y₁ b) (h22 : P.Entry x₂ y₂ c) (hac : a ≠ c) : Nonempty (H.Copy G) := by
  have hx : x₁ ≠ x₂ := by
    rintro rfl
    exact hac ((P.entry_functional hU h11 h21).trans (P.entry_functional hU h12 h22))
  have hy : y₁ ≠ y₂ := by
    rintro rfl
    exact hac ((P.entry_functional hU h11 h12).trans (P.entry_functional hU h21 h22))
  have hab : a ≠ b := by
    rintro rfl
    exact hy (P.entry_row_inj hU h11 h12)
  have hbc : b ≠ c := by
    rintro rfl
    exact hy (P.entry_row_inj hU h21 h22)
  obtain ⟨l₁₁, x11, y11, z11⟩ := h11
  obtain ⟨l₁₂, x12, y12, z12⟩ := h12
  obtain ⟨l₂₁, x21, y21, z21⟩ := h21
  obtain ⟨l₂₂, x22, y22, z22⟩ := h22
  -- Transversals at different positions differ in at least one coordinate.
  have diff {i : Axis} {u v : P.Part i} {l m : P.Clean} (huv : u ≠ v)
      (hl : P.meet l i = u) (hm : P.meet m i = v) : l ≠ m := by
    rintro rfl
    exact huv (hl.symm.trans hm)
  let f : Vertex → V := Sum.elim P.pointVertex P.lineVertex ∘
    Sum.map (P.pointRole x₁ x₂ y₁ y₂ a b c) (P.lineRole l₁₁ l₁₂ l₂₁ l₂₂)
  have hf : Function.Injective f := (P.roles_injective hU).comp <|
    (P.pointRole_injective hx hy hab hac hbc).sumMap (P.lineRole_injective
      (diff hy y11 y12) (diff hx x11 x21) (diff hx x11 x22)
      (diff hx x12 x21) (diff hx x12 x22) (diff hy y21 y22))
  have anchor {i : Axis} (x : P.Part i) : G.Adj (x : V) (P.line i) := x.property.1.1.symm
  have trans {i : Axis} {x : P.Part i} {l : P.Clean} (h : P.meet l i = x) :
      G.Adj (x : V) (l : V) := ((P.meet_eq_iff hU l x).1 h).symm
  -- Check exactly the entries in the seven column supports; nonedges are irrelevant.
  have inc {p : Point} {k : Line} (h : p ∈ column k) : G.Adj (f (.inl p)) (f (.inr k)) := by
    cases k <;> simp only [column, mem_insert, mem_singleton] at h
    · rcases h with rfl | rfl | rfl
      exacts [P.through .row, anchor x₁, anchor x₂]
    · rcases h with rfl | rfl | rfl
      exacts [P.through .col, anchor y₁, anchor y₂]
    · rcases h with rfl | rfl | rfl | rfl
      exacts [P.through .symbol, anchor a, anchor b, anchor c]
    · rcases h with rfl | rfl | rfl
      exacts [trans x11, trans y11, trans z11]
    · rcases h with rfl | rfl | rfl
      exacts [trans x12, trans y12, trans z12]
    · rcases h with rfl | rfl | rfl
      exacts [trans x21, trans y21, trans z21]
    · rcases h with rfl | rfl | rfl
      exacts [trans x22, trans y22, trans z22]
  refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
  rintro (p | k) (q | j) h
  · cases h
  · exact inc h
  · exact (inc h).symm
  · cases h

/-- The diagonal implication for the relation, including degenerate rectangles. -/
theorem entry_rectangle (hU : CodegUnique G) (hF : H.Free G)
    {x₁ x₂ : P.X} {y₁ y₂ : P.Y} {a b c : P.Z}
    (h11 : P.Entry x₁ y₁ a) (h12 : P.Entry x₁ y₂ b)
    (h21 : P.Entry x₂ y₁ b) (h22 : P.Entry x₂ y₂ c) : a = c := by
  by_contra hac
  exact hF (P.copy_of_bad_rectangle hU h11 h12 h21 h22 hac)

/-- Equal off-diagonal symbols force equal diagonal symbols in every completely
filled rectangle of an `H`-free graph. -/
theorem rectangle (hU : CodegUnique G) (hF : H.Free G)
    {x₁ x₂ : P.X} {y₁ y₂ : P.Y} {a b c : P.Z}
    (h11 : P.cell x₁ y₁ = some a) (h12 : P.cell x₁ y₂ = some b)
    (h21 : P.cell x₂ y₁ = some b) (h22 : P.cell x₂ y₂ = some c) : a = c :=
  P.entry_rectangle hU hF ((P.cell_eq_some_iff hU).1 h11) ((P.cell_eq_some_iff hU).1 h12)
    ((P.cell_eq_some_iff hU).1 h21) ((P.cell_eq_some_iff hU).1 h22)

end Rectangle

end Pencil
end
end LatinExtract
end Erdos713
