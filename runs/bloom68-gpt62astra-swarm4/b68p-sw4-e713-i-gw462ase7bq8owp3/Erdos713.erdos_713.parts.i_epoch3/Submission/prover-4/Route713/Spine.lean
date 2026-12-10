import FormalConjecturesUtil

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Physical square books and fresh lenses

A `Spine G x s k` embeds the **entire** labelled book: its spine is `x–s`, and
its other edges are the `k` paths `x–aᵢ–bᵢ–s`. Its sheet includes both spine
ends. Two 9-books at `x` suffice; there is no disjointness condition between
them. One has partner different from the second common neighbor `y`. Deleting
one page of that book leaves an 8-book missing `y`, even when `y` was an
interior label. Adding `y` gives all 19 distinct internal roles of the lens.
-/

namespace Route713

open Finset SimpleGraph

/-- Two spine ends and both labelled interiors of each page. -/
inductive SpineRole (k : ℕ) where
  | l | r | a (i : Fin k) | b (i : Fin k)
  deriving DecidableEq, Fintype

namespace SpineRole

variable {k m : ℕ}

/-- One orientation of the edges of the ordinary square book. -/
def arc : SpineRole k → SpineRole k → Prop
  | .l, .r | .l, .a _ | .b _, .r => True
  | .a i, .b j => i = j
  | _, _ => False

private def roleEquiv (k : ℕ) : SpineRole k ≃ Bool ⊕ (Bool × Fin k) where
  toFun
    | .l => .inl false
    | .r => .inl true
    | .a i => .inr (false, i)
    | .b i => .inr (true, i)
  invFun
    | .inl false => .l
    | .inl true => .r
    | .inr (false, i) => .a i
    | .inr (true, i) => .b i
  left_inv := by rintro (_|_|i|i) <;> rfl
  right_inv := by rintro (b|⟨b,i⟩) <;> cases b <;> rfl

@[simp] theorem card (k : ℕ) : Fintype.card (SpineRole k) = 2 + 2 * k := by
  simpa using Fintype.card_congr (roleEquiv k)

/-- Reading a book from its other end reverses both page sides. -/
def rev : SpineRole k → SpineRole k
  | .l => .r | .r => .l | .a i => .b i | .b i => .a i

@[simp] theorem rev_rev (u : SpineRole k) : rev (rev u) = u := by cases u <;> rfl

def revEquiv (k : ℕ) : SpineRole k ≃ SpineRole k := ⟨rev, rev, rev_rev, rev_rev⟩

theorem arc_rev {u v : SpineRole k} (h : arc u v) : arc (rev v) (rev u) := by
  cases u <;> cases v <;> simp_all [arc, rev]

/-- Keep a specified family of pages and both ends. -/
def reindex (j : Fin m ↪ Fin k) : SpineRole m ↪ SpineRole k where
  toFun
    | .l => .l | .r => .r | .a i => .a (j i) | .b i => .b (j i)
  inj' := by rintro (_|_|i|i) (_|_|i'|i') h <;> simp_all

theorem arc_reindex (j : Fin m ↪ Fin k) {u v : SpineRole m} (h : arc u v) :
    arc (reindex j u) (reindex j v) := by
  cases u <;> cases v <;> first | exact False.elim h | exact trivial | exact congrArg j h

private theorem skip_ne_a (i : Fin (k + 1)) (u : SpineRole k) :
    reindex i.succAboveEmb u ≠ .a i := by
  cases u <;> simp [reindex, Fin.succAbove_ne]

private theorem skip_ne_b (i : Fin (k + 1)) (u : SpineRole k) :
    reindex i.succAboveEmb u ≠ .b i := by
  cases u <;> simp [reindex, Fin.succAbove_ne]

end SpineRole

variable {V : Type*}

/-- An injective placement of a `k`-page book with specified physical spine. -/
structure Spine (G : SimpleGraph V) (x y : V) (k : ℕ) where
  emb : SpineRole k ↪ V
  l_eq : emb .l = x
  r_eq : emb .r = y
  valid : ∀ ⦃u v⦄, SpineRole.arc u v → G.Adj (emb u) (emb v)

namespace Spine

variable {G : SimpleGraph V} {x s : V} {k m : ℕ}

/-- The `x`-side page interiors. -/
abbrev a (p : Spine G x s k) (i : Fin k) := p.emb (.a i)
/-- The `s`-side page interiors. -/
abbrev b (p : Spine G x s k) (i : Fin k) := p.emb (.b i)

theorem adj (p : Spine G x s k) : G.Adj x s := by
  simpa only [p.l_eq, p.r_eq] using p.valid (show SpineRole.arc (.l : SpineRole k) .r from trivial)

theorem adj_a (p : Spine G x s k) (i : Fin k) : G.Adj x (p.a i) := by
  simpa only [p.l_eq] using p.valid (show SpineRole.arc .l (.a i) from trivial)

theorem adj_ab (p : Spine G x s k) (i : Fin k) : G.Adj (p.a i) (p.b i) :=
  p.valid (show SpineRole.arc (.a i) (.b i) from rfl)

theorem adj_b (p : Spine G x s k) (i : Fin k) : G.Adj (p.b i) s := by
  simpa only [p.r_eq] using p.valid (show SpineRole.arc (.b i) .r from trivial)

/-- All `2 + 2*k` physical labels; neither end is omitted. -/
def sheet (p : Spine G x s k) : Finset V := univ.map p.emb

@[simp] theorem mem_sheet (p : Spine G x s k) {v : V} :
    v ∈ p.sheet ↔ ∃ u, p.emb u = v := by simp [sheet]

theorem mem_sheet_apply (p : Spine G x s k) (u : SpineRole k) : p.emb u ∈ p.sheet :=
  p.mem_sheet.mpr ⟨u, rfl⟩

@[simp] theorem card_sheet (p : Spine G x s k) : p.sheet.card = 2 + 2 * k := by simp [sheet]

def symm (p : Spine G x s k) : Spine G s x k where
  emb := (SpineRole.revEquiv k).toEmbedding.trans p.emb
  l_eq := p.r_eq
  r_eq := p.l_eq
  valid := fun {_ _} h => (p.valid (SpineRole.arc_rev h)).symm

@[simp] theorem sheet_symm (p : Spine G x s k) : p.symm.sheet = p.sheet := by
  ext v
  simp only [mem_sheet]
  constructor
  · rintro ⟨u, h⟩; exact ⟨u.rev, h⟩
  · rintro ⟨u, rfl⟩; exact ⟨u.rev, congrArg p.emb u.rev_rev⟩

/-- Restrict the book to a subsequence of pages. -/
def reindex (p : Spine G x s k) (j : Fin m ↪ Fin k) : Spine G x s m where
  emb := (SpineRole.reindex j).trans p.emb
  l_eq := p.l_eq
  r_eq := p.r_eq
  valid := fun {_ _} h => p.valid (SpineRole.arc_reindex j h)

theorem sheet_reindex_subset (p : Spine G x s k) (j : Fin m ↪ Fin k) :
    (p.reindex j).sheet ⊆ p.sheet := by
  intro v hv
  obtain ⟨u, rfl⟩ := (p.reindex j).mem_sheet.mp hv
  exact p.mem_sheet_apply (SpineRole.reindex j u)

/-- One deletion always removes a specified non-end label from the sheet.
When it is already absent, the deleted page can be arbitrary. -/
theorem drop_avoiding (p : Spine G x s (k + 1)) (y : V) (hx : x ≠ y) (hs : s ≠ y) :
    ∃ q : Spine G x s k, q.sheet ⊆ p.sheet ∧ y ∉ q.sheet := by
  classical
  by_cases hy : y ∈ p.sheet
  · obtain ⟨u, hu⟩ := p.mem_sheet.mp hy
    cases u with
    | l => exact (hx (p.l_eq.symm.trans hu)).elim
    | r => exact (hs (p.r_eq.symm.trans hu)).elim
    | a i =>
      refine ⟨p.reindex i.succAboveEmb, p.sheet_reindex_subset _, ?_⟩
      rintro hmem
      obtain ⟨u, h⟩ := (p.reindex i.succAboveEmb).mem_sheet.mp hmem
      exact SpineRole.skip_ne_a i u (p.emb.injective (h.trans hu.symm))
    | b i =>
      refine ⟨p.reindex i.succAboveEmb, p.sheet_reindex_subset _, ?_⟩
      rintro hmem
      obtain ⟨u, h⟩ := (p.reindex i.succAboveEmb).mem_sheet.mp hmem
      exact SpineRole.skip_ne_b i u (p.emb.injective (h.trans hu.symm))
  · exact ⟨p.reindex (0 : Fin (k + 1)).succAboveEmb, p.sheet_reindex_subset _,
      fun h => hy (p.sheet_reindex_subset _ h)⟩

end Spine

variable {G : SimpleGraph V} {x s t h w y : V}

/-- The two sheets at `x` may overlap arbitrarily. -/
def spineRef [DecidableEq V] (p : Spine G x s 9) (q : Spine G x t 9) : Finset V :=
  p.sheet ∪ q.sheet

theorem card_spineRef_le [DecidableEq V] (p : Spine G x s 9) (q : Spine G x t 9) :
    (spineRef p q).card ≤ 40 := by simpa [spineRef] using card_union_le p.sheet q.sheet

/-- `none` is the second common neighbor `y`. `some .l` is the first (`x`),
`some .r` is its spine partner, and the other 16 labels are the page interiors. -/
abbrev LensRole := Option (SpineRole 8)

/-- An injection of *all* the lens-internal roles into the ordinary host. -/
structure LensPlacement (G : SimpleGraph V) (h w : V) where
  emb : LensRole ↪ V
  distinct : h ≠ w
  fresh : ∀ i, emb i ≠ h ∧ emb i ≠ w
  hx : G.Adj h (emb (some .l))
  hy : G.Adj h (emb none)
  wx : G.Adj w (emb (some .l))
  wy : G.Adj w (emb none)
  book : ∀ ⦃u v⦄, SpineRole.arc u v → G.Adj (emb (some u)) (emb (some v))

/-- The finite label set is exactly the range, not just a superset of the supporting roles. -/
def ActualLens (G : SimpleGraph V) (h w : V) (E : Finset V) : Prop :=
  ∃ p : LensPlacement G h w, univ.map p.emb = E

theorem ActualLens.card {E : Finset V} (hl : ActualLens G h w E) : E.card = 19 := by
  obtain ⟨p, rfl⟩ := hl
  simp [LensRole]

/-- Extend the surviving book by the other common neighbor. The three distinguished
labels are the *specified* `x`, `y` and spine partner `s`. -/
theorem placement_of_spine [DecidableEq V] (p : Spine G x s 9) (hs : s ≠ y) (hxy : x ≠ y)
    (hhw : h ≠ w) (hhx : G.Adj h x) (hwx : G.Adj w x) (hhy : G.Adj h y) (hwy : G.Adj w y)
    (hh : h ∉ p.sheet) (hw : w ∉ p.sheet) :
    ∃ c : LensPlacement G h w, c.emb (some .l) = x ∧ c.emb none = y ∧
      c.emb (some .r) = s ∧ univ.map c.emb ⊆ insert y p.sheet := by
  obtain ⟨q, hsub, hy⟩ := p.drop_avoiding y hxy hs
  let e : LensRole ↪ V := q.emb.optionElim y (fun ⟨i, hi⟩ => hy (q.mem_sheet.mpr ⟨i, hi⟩))
  let c : LensPlacement G h w := {
    emb := e, distinct := hhw
    fresh := by
      rintro (_|i)
      · exact ⟨hhy.ne.symm, hwy.ne.symm⟩
      · have hi := hsub (q.mem_sheet_apply i)
        exact ⟨fun he => hh (he ▸ hi), fun he => hw (he ▸ hi)⟩
    hx := by change G.Adj h (q.emb .l); rwa [q.l_eq]
    hy := hhy
    wx := by change G.Adj w (q.emb .l); rwa [q.l_eq]
    wy := hwy
    book := fun {_ _} ha => q.valid ha }
  refine ⟨c, q.l_eq, rfl, q.r_eq, ?_⟩
  intro v hv
  obtain ⟨i, _, rfl⟩ := mem_map.mp hv
  cases i with
  | none => exact mem_insert_self ..
  | some i => exact mem_insert_of_mem (hsub (q.mem_sheet_apply i))

/-- Pair deployment in any reference set containing the two selected sheets.
Choose a spine partner other than `y`; `y` can still be an interior, in which
case `drop_avoiding` deletes its page. -/
theorem placement_of_pair [DecidableEq V] (p : Spine G x s 9) (q : Spine G x t 9)
    (hst : s ≠ t) {ref : Finset V} (hp : p.sheet ⊆ ref) (hq : q.sheet ⊆ ref)
    (hhw : h ≠ w) (hhx : G.Adj h x) (hwx : G.Adj w x) (hhy : G.Adj h y) (hwy : G.Adj w y)
    (hxy : x ≠ y) (hh : h ∉ ref) (hw : w ∉ ref) :
    ∃ c : LensPlacement G h w, c.emb (some .l) = x ∧ c.emb none = y ∧
      (c.emb (some .r) = s ∨ c.emb (some .r) = t) ∧ univ.map c.emb ⊆ insert x (insert y ref) := by
  obtain ⟨s', hs', r, hr, hsy⟩ : ∃ s' : V, (s' = s ∨ s' = t) ∧
      ∃ r : Spine G x s' 9, r.sheet ⊆ ref ∧ s' ≠ y := by
    by_cases hsy : s = y
    · exact ⟨t, Or.inr rfl, q, hq, fun hty => hst (hsy.trans hty.symm)⟩
    · exact ⟨s, Or.inl rfl, p, hp, hsy⟩
  obtain ⟨c, hc, hy, hpartner, hsub⟩ := placement_of_spine r hsy hxy hhw hhx hwx hhy hwy
    (fun h => hh (hr h)) (fun h => hw (hr h))
  exact ⟨c, hc, hy, hpartner ▸ hs',
    hsub.trans ((insert_subset_insert _ hr).trans (subset_insert ..))⟩

/-- Forget the chosen labels but retain the exact internal range and its locality. -/
theorem lens_of_pair_subset [DecidableEq V] (p : Spine G x s 9) (q : Spine G x t 9)
    (hst : s ≠ t) {ref : Finset V} (hp : p.sheet ⊆ ref) (hq : q.sheet ⊆ ref)
    (hhw : h ≠ w) (hhx : G.Adj h x) (hwx : G.Adj w x) (hhy : G.Adj h y) (hwy : G.Adj w y)
    (hxy : x ≠ y) (hh : h ∉ ref) (hw : w ∉ ref) :
    ∃ E, ActualLens G h w E ∧ E ⊆ insert x (insert y ref) := by
  obtain ⟨c, -, -, -, hsub⟩ := placement_of_pair p q hst hp hq hhw hhx hwx hhy hwy hxy hh hw
  exact ⟨univ.map c.emb, ⟨c, rfl⟩, hsub⟩

/-- Deployment with the literal union of the two selected sheets. -/
theorem lens_of_pair [DecidableEq V] (p : Spine G x s 9) (q : Spine G x t 9) (hst : s ≠ t)
    (hhw : h ≠ w) (hhx : G.Adj h x) (hwx : G.Adj w x) (hhy : G.Adj h y) (hwy : G.Adj w y)
    (hxy : x ≠ y) (hh : h ∉ spineRef p q) (hw : w ∉ spineRef p q) :
    ∃ E, ActualLens G h w E ∧ E ⊆ insert x (insert y (spineRef p q)) :=
  lens_of_pair_subset p q hst subset_union_left subset_union_right hhw hhx hwx hhy hwy hxy hh hw

end Route713
