import Submission.Rows
import Submission.Extension

/-!
# Choosing the final neighborhood

Use one slice from each row. Its label is different from every label used on
that row by a later request. Thus a copy of a request has neighbors in at most
one earlier selected row, and the entire selection is triangle-free.

Use the extension property to take a vertex `z` adjacent to this selection
and to no other vertices in the guards. The guard lemma makes its pattern on
each initial segment available, so the diagonal lemma gives a block in each
selected slice on which a listed pattern agrees with `z`.

For two such blocks in rows `r < s`, let `x` be the vertex in the later block
copying the pattern for the earlier block. For each `y` in the earlier block,
`xy` has the same color as `zy`. Unless there is a monochromatic triangle,
the color of `zx` must therefore be new relative to the earlier block. Thus
the sets of colors from `z` to the blocks must be pairwise distinct.
-/

open Cardinal Set SimpleGraph

namespace Erdos595

/-- We do not even need to assume symmetry of the edge coloring. -/
def AvoidsTriangle {V : Type} (G : SimpleGraph V) (c : V → V → ℕ) : Prop :=
  ∀ z x y, G.Adj z x → G.Adj z y → G.Adj x y → c z x = c z y → c z y = c x y → False

variable {R V : Type} [LinearOrder R]

structure Table (D : R → Type) (G : SimpleGraph V) (c : V → V → ℕ) (κ : Cardinal.{0}) where
  row : ∀ r, Row D G c κ r
  step : ∀ r, Follows (fun s _ => row s) (row r)

namespace Table

variable {D : R → Type} {G : SimpleGraph V} {c : V → V → ℕ} {κ : Cardinal.{0}}
  (T : Table D G c κ)

abbrev before (r : R) : Earlier D G c κ r := fun s _ => T.row s

def finalLabel (r : R) : Label D := {t | t ∉ ((T.row t.1).book t.2).label r}

lemma label_ne (r s : R) (d : D s) : T.finalLabel r ≠ ((T.row s).book d).label r := by
  intro h
  have hi := Set.ext_iff.mp h (⟨s, d⟩ : Σ s, D s)
  exact iff_not_self hi.symm

def chosen (r : R) : Set V := slice (T.row r).place (T.row r).pivot (T.finalLabel r)
def active : Set V := ⋃ r, T.chosen r
def bans : Set V := ⋃ r, (T.row r).ban

lemma outside {r s : R} (hrs : r < s) {y : V} (hy : y ∈ range (T.row s).place) :
    y ∉ (T.row r).ban := by
  obtain ⟨a, rfl⟩ := hy
  intro h
  exact (T.step s).fresh a (mem_pastBan hrs h)

lemma sameRow {r s : R} {y : V} (hr : y ∈ range (T.row r).place)
    (hs : y ∈ range (T.row s).place) : r = s := by
  rcases lt_trichotomy r s with h | h | h
  · exact (T.outside h hs ((T.row r).inside hr)).elim
  · exact h
  · exact (T.outside h hr ((T.row s).inside hs)).elim

/-- A listed pattern can touch the final selection only in its own row. -/
lemma touched (r : R) (d : D r) {s : R} {y : V} (hy : y ∈ T.chosen s)
    (hp : ((T.row r).book d).pat y ≠ none) : y ∈ range (T.row r).place := by
  rcases ((T.step r).allowed d).2 y hp with h | ⟨u, _, h⟩
  · exact slice_range h
  · have : s = u := T.sameRow (slice_range hy) (slice_range h)
    subst u
    exact (T.label_ne s r d (slice_unique (T.row s).inj hy h)).elim

/-- For a vertex in row `r`, all its earlier neighbors in the selection belong
to the same independent row: the one whose pattern the vertex copies. -/
lemma neighbor_row {r s : R} (a : Cell D r) (hs : s ≤ r) {y : V} (hy : y ∈ T.chosen s)
    (hadj : G.Adj ((T.row r).place a) y) : y ∈ range (T.row a.2.1.1).place := by
  rcases lt_or_eq_of_le hs with h | rfl
  · apply T.touched a.2.1.1 a.2.2 hy
    have hb : y ∈ pastBan (T.before r) := mem_pastBan h ((T.row s).inside (slice_range hy))
    exact ((T.step r).copies a y hb).symm.trans_ne (seen_ne_none.mpr hadj)
  · obtain ⟨b, rfl⟩ := slice_range hy
    exact ((T.row s).indep a b hadj).elim

lemma latest {r s t : R} (hs : s ≤ r) (ht : t ≤ r) {a b d : V}
    (ha : a ∈ T.chosen r) (hb : b ∈ T.chosen s) (hd : d ∈ T.chosen t)
    (hab : G.Adj a b) (had : G.Adj a d) (hbd : G.Adj b d) : False := by
  obtain ⟨i, rfl⟩ := slice_range ha
  obtain ⟨j, rfl⟩ := T.neighbor_row i hs hb hab
  obtain ⟨k, rfl⟩ := T.neighbor_row i ht hd had
  exact (T.row i.2.1.1).indep j k hbd

lemma triangleFree : ∀ a ∈ T.active, ∀ b ∈ T.active, ∀ d ∈ T.active,
    G.Adj a b → G.Adj a d → G.Adj b d → False := by
  intro a ha b hb d hd hab had hbd
  obtain ⟨r, ha⟩ := mem_iUnion.mp ha
  obtain ⟨s, hb⟩ := mem_iUnion.mp hb
  obtain ⟨t, hd⟩ := mem_iUnion.mp hd
  rcases le_total r s with h | h
  · rcases le_total s t with l | l
    · exact T.latest (h.trans l) l hd ha hb had.symm hbd.symm hab
    · exact T.latest h l hb ha hd hab.symm hbd had
  · rcases le_total r t with l | l
    · exact T.latest l (h.trans l) hd ha hb had.symm hbd.symm hab
    · exact T.latest h l ha hb hd hab had hbd

lemma in_bans {r : R} {y : V} (hy : y ∈ range (T.row r).place) : y ∈ T.bans :=
  mem_iUnion.mpr ⟨r, (T.row r).inside hy⟩

lemma finalVertex (hκ : ℵ₀ ≤ κ) (hr : #R ≤ κ) (ext : ExtensionProperty G κ) :
    ∃ z, z ∉ T.bans ∧ ∀ y ∈ T.bans, G.Adj z y ↔ y ∈ T.active := by
  have small : #T.bans ≤ κ := boundFamily hκ hr _ fun r => (T.row r).small
  apply ext _ _ small _ T.triangleFree
  intro y hy
  obtain ⟨r, h⟩ := mem_iUnion.mp hy
  exact T.in_bans (slice_range h)

variable {z : V}

lemma seesBlock (hz : ∀ y ∈ T.bans, G.Adj z y ↔ y ∈ T.active) (r : R) (i : Block D r)
    (hi : i (T.row r).pivot = T.finalLabel r) (k : Slot D r) :
    G.Adj z ((T.row r).place (i, k)) := by
  apply (hz _ (T.in_bans (r := r) (mem_range_self (i, k)))).mpr
  exact mem_iUnion.mpr ⟨r, i, k, hi, rfl⟩

/-- On a block of the selected slice, `z` has exactly the same colors as
one of the entries in the book. -/
lemma matchBlock (hz0 : z ∉ T.bans) (hz : ∀ y ∈ T.bans, G.Adj z y ↔ y ∈ T.active)
    (r : R) : ∃ (i : Block D r) (e : D r), i (T.row r).pivot = T.finalLabel r ∧
      ∀ k : Slot D r, ((T.row r).book e).pat ((T.row r).place (i, k)) =
        some (c z ((T.row r).place (i, k))) := by
  classical
  -- Read just the pattern on this guard. No later vertex is in the guard.
  let p := fun y => if y ∈ (T.row r).ban then seen G c z y else none
  have eqn (y) (hy : y ∈ (T.row r).ban) : seen G c z y = p y := by simp [p, hy]
  have hs (y) (hy : p y ≠ none) :
      y ∈ T.chosen r ∨ ∃ (s : R) (_ : s < r), y ∈ T.chosen s := by
    have hb : y ∈ (T.row r).ban := by
      by_contra h
      exact hy (by simp [p, h])
    have hadj : G.Adj z y := seen_ne_none.mp ((eqn y hb).trans_ne hy)
    obtain ⟨s, h⟩ := mem_iUnion.mp ((hz y (mem_iUnion.mpr ⟨r, hb⟩)).mp hadj)
    rcases lt_trichotomy s r with hlt | rfl | hgt
    · exact Or.inr ⟨s, hlt, h⟩
    · exact Or.inl h
    · exact (T.outside hgt (slice_range h) hb).elim
  have av : Available G c κ p := by
    refine (T.step r).guards.2 z (fun h => hz0 (mem_iUnion.mpr ⟨r, h⟩)) p ?_ eqn
    intro y hy
    rcases hs y hy with h | ⟨s, hsr, h⟩
    · exact Or.inr (slice_range h)
    · exact Or.inl (mem_pastSet hsr (slice_range h))
  let t : Request D V := ⟨T.finalLabel, p⟩
  obtain ⟨i, e, hi, he⟩ := (T.step r).matching t ⟨av, hs⟩
  refine ⟨i, e, hi, fun k => ?_⟩
  exact (he k).symm.trans ((eqn _ ((T.row r).inside (mem_range_self (i, k)))).symm.trans
    (seen_of_adj (T.seesBlock hz r i hi k)))

include T in
lemma distinctPalettes (hκ : ℵ₀ ≤ κ) (hr : #R ≤ κ) (ext : ExtensionProperty G κ)
    (avoid : AvoidsTriangle G c) : ∃ p : R → Set ℕ, Function.Injective p := by
  obtain ⟨z, hz0, hz⟩ := T.finalVertex hκ hr ext
  choose i e hi he using T.matchBlock hz0 hz
  let p := fun r => range (fun k : Slot D r => c z ((T.row r).place (i r, k)))
  -- In the later block, the copy of the matching request has a color from `z`
  -- which cannot have occurred in the earlier block.
  have diff (r s : R) (hrs : r < s) : p r ≠ p s := by
    intro eq
    let a : Cell D s := (i s, ⟨⟨r, hrs⟩, e r⟩)
    let x := (T.row s).place a
    have hx : G.Adj z x := T.seesBlock hz s (i s) (hi s) a.2
    have col : c z x ∈ p r := by rw [eq]; exact ⟨a.2, rfl⟩
    obtain ⟨k, hk⟩ := col
    let y := (T.row r).place (i r, k)
    have hy : G.Adj z y := T.seesBlock hz r (i r) (hi r) k
    have hban : y ∈ pastBan (T.before s) :=
      mem_pastBan hrs ((T.row r).inside (mem_range_self (i r, k)))
    have heq : seen G c x y = some (c z y) := ((T.step s).copies a y hban).trans (he r k)
    obtain ⟨hxy, hc⟩ := seen_eq_some.mp heq
    exact avoid z x y hx hy hxy hk.symm hc.symm
  refine ⟨p, fun r s h => ?_⟩
  rcases lt_trichotomy r s with hlt | heq | hgt
  · exact (diff r s hlt h).elim
  · exact heq
  · exact (diff s r hgt h.symm).elim

end Table

/-- The palette argument works for any chosen well order of rows. The cardinal bounds
are fixed before choosing the graph, hence before seeing the edge coloring. -/
theorem forceInjection (R : Type) [LinearOrder R] [WellFoundedLT R] :
    ∃ (V : Type) (_ : Infinite V) (G : SimpleGraph V), G.CliqueFree 4 ∧
      ∀ c, AvoidsTriangle G c → ∃ p : R → Set ℕ, Function.Injective p := by
  obtain ⟨D, large⟩ := exists_lengths R
  let μ := (ℵ₀ ⊔ #R) ⊔ ⨆ r : R, #(Cell D r)
  have hμ : ℵ₀ ≤ μ := le_sup_left.trans le_sup_left
  have hr : #R ≤ μ := le_sup_right.trans le_sup_left
  have hc (s : R) : #(Cell D s) ≤ μ :=
    (le_ciSup (f := fun r => #(Cell D r)) Cardinal.bddAbove_of_small s).trans le_sup_right
  obtain ⟨V, hinf, G, h4, ext⟩ := exists_extension_graph (capacity μ) (hμ.trans le_capacity)
  refine ⟨V, hinf, G, h4, fun c h => ?_⟩
  obtain ⟨w, hw⟩ := makeRows (c := c) hμ hr hc (G := G) ext large
  let T : Table D G c (capacity μ) := ⟨w, hw⟩
  exact T.distinctPalettes (hμ.trans le_capacity) (hr.trans le_capacity) ext h

/-- With more than continuum many rows, there is no room for distinct palettes. -/
theorem ramsey_graph :
    ∃ (V : Type) (_ : Infinite V) (G : SimpleGraph V), G.CliqueFree 4 ∧
      ∀ c, ¬AvoidsTriangle G c := by
  obtain ⟨ord, wf⟩ := exists_wellFoundedLT (Set (Set ℕ))
  obtain ⟨V, hinf, G, h4, h⟩ := @forceInjection (Set (Set ℕ)) ord wf
  refine ⟨V, hinf, G, h4, fun c hc => ?_⟩
  obtain ⟨p, hp⟩ := h c hc
  exact Function.cantor_injective p hp

end Erdos595
