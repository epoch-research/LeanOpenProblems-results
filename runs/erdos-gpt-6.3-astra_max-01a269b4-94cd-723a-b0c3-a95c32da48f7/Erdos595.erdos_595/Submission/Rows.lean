import Submission.Patterns

/-!
# Rows of blocks

Given a graph with the extension property and an arbitrary countable edge coloring,
construct independent rows in a well order. Each row has a list of reusable patterns
(its `book`). Every block in a later row has one vertex realizing each earlier listed
pattern on the earlier rows. Patterns on the list are required to be supported on at
most one slice of each earlier row. The diagonal selection lemma makes it possible to
find a listed pattern agreeing with the pattern of a new vertex on at least one
whole block in the selected slice.
-/

open Cardinal Set SimpleGraph

namespace Erdos595

variable {R V : Type}

/-- The labels are chosen large enough to avoid one label per book entry in
all the rows simultaneously. -/
abbrev Label (D : R → Type) := Set (Σ r, D r)
abbrev Block (D : R → Type) (r : R) := D r → Label D

structure Request (D : R → Type) (V : Type) where
  label : R → Label D
  pat : V → Option ℕ

variable [LinearOrder R]

abbrev Cell (D : R → Type) (r : R) := Block D r × Slot D r

variable {D : R → Type} {r : R} {κ μ : Cardinal.{0}}
  {G : SimpleGraph V} {c : V → V → ℕ}

/-- The vertices of all blocks whose `d` coordinate is `l`. -/
def slice (v : Cell D r → V) (d : D r) (l : Label D) : Set V :=
  {y | ∃ (i : Block D r) (k : Slot D r), i d = l ∧ v (i, k) = y}

lemma slice_range {v : Cell D r → V} {d : D r} {l : Label D} :
    slice v d l ⊆ range v := by
  rintro _ ⟨i, k, _, rfl⟩
  exact ⟨(i, k), rfl⟩

lemma slice_unique {v : Cell D r → V} (hv : Function.Injective v)
    {d : D r} {l l' : Label D} {y : V} (h : y ∈ slice v d l) (h' : y ∈ slice v d l') :
    l = l' := by
  obtain ⟨i, k, hi, rfl⟩ := h
  obtain ⟨i', k', hi', heq⟩ := h'
  have : i' = i := congrArg Prod.fst (hv heq)
  exact hi.symm.trans (this ▸ hi')

structure Row (D : R → Type) (G : SimpleGraph V) (c : V → V → ℕ) (κ : Cardinal.{0}) (r : R) where
  place : Cell D r → V
  book : D r → Request D V
  pivot : D r
  ban : Set V
  small : #ban ≤ κ
  inside : range place ⊆ ban
  inj : Function.Injective place
  indep : ∀ a b, ¬G.Adj (place a) (place b)
  available : ∀ d, Available G c κ (book d).pat
  supported : ∀ d y, (book d).pat y ≠ none → y ∈ ban

abbrev Earlier (D : R → Type) (G : SimpleGraph V) (c : V → V → ℕ) (κ : Cardinal.{0}) (r : R) :=
  ∀ s, s < r → Row D G c κ s

def pastBan (g : Earlier D G c κ r) := ⋃ s : {s // s < r}, (g s.1 s.2).ban

def pastSet (g : Earlier D G c κ r) := ⋃ s : {s // s < r}, range (g s.1 s.2).place

lemma mem_pastBan {g : Earlier D G c κ r} {s : R} (hs : s < r) {y : V}
    (hy : y ∈ (g s hs).ban) : y ∈ pastBan g :=
  mem_iUnion.mpr ⟨⟨s, hs⟩, hy⟩

lemma mem_pastSet {g : Earlier D G c κ r} {s : R} (hs : s < r) {y : V}
    (hy : y ∈ range (g s hs).place) : y ∈ pastSet g :=
  mem_iUnion.mpr ⟨⟨s, hs⟩, hy⟩

/-- A request at coordinate `d` can use the `d` slice it specifies in this row,
and one slice at the fixed pivot of each earlier row. -/
def Allowed (g : Earlier D G c κ r) (v : Cell D r → V) (d : D r) (t : Request D V) : Prop :=
  Available G c κ t.pat ∧ ∀ y, t.pat y ≠ none →
    y ∈ slice v d (t.label r) ∨
      ∃ (s : R) (hs : s < r), y ∈ slice (g s hs).place (g s hs).pivot (t.label s)

/-- What a new row must satisfy relative to all its predecessors. -/
structure Follows (g : Earlier D G c κ r) (w : Row D G c κ r) : Prop where
  fresh : ∀ a, w.place a ∉ pastBan g
  copies : ∀ (a : Cell D r) y, y ∈ pastBan g →
    seen G c (w.place a) y = ((g a.2.1.1 a.2.1.2).book a.2.2).pat y
  guards : Guards G c κ (pastSet g ∪ range w.place) w.ban
  allowed : ∀ d, Allowed g w.place d (w.book d)
  matching : ∀ t, Allowed g w.place w.pivot t →
    ∃ (i : Block D r) (e : D r), i w.pivot = t.label r ∧
      ∀ k, t.pat (w.place (i, k)) = (w.book e).pat (w.place (i, k))

lemma makeRow (hμ : ℵ₀ ≤ μ) (hr : #R ≤ μ) (hc : ∀ s, #(Cell D s) ≤ μ)
    (ext : ExtensionProperty G (capacity μ))
    (large : ∀ f : D r → Slot D r → Option ℕ, ¬Function.Injective f)
    (g : Earlier D G c (capacity μ) r) : ∃ w, Follows g w := by
  have hκ := hμ.trans le_capacity
  have hi := (mk_subtype_le (fun s : R => s < r)).trans hr
  have hA : #(pastBan g) ≤ capacity μ :=
    boundFamily hκ (hi.trans le_capacity) _ fun s => (g s.1 s.2).small
  have hU : #(pastSet g) ≤ μ :=
    boundFamily hμ hi _ fun s => mk_range_le.trans (hc s.1)
  -- Realize every earlier list once in every block.
  let p := fun a : Cell D r => ((g a.2.1.1 a.2.1.2).book a.2.2).pat
  have hav (a : Cell D r) : Available G c (capacity μ) (p a) :=
    (g a.2.1.1 a.2.1.2).available a.2.2
  have hsup (a : Cell D r) (y : V) (hy : p a y ≠ none) : y ∈ pastBan g :=
    mem_pastBan a.2.1.2 ((g a.2.1.1 a.2.1.2).supported a.2.2 y hy)
  obtain ⟨v, vinj, vfresh, vind, vcopy⟩ := independentCopies G c hκ
    ((hc r).trans le_capacity) (pastBan g) hA p hav hsup
  obtain ⟨B, hB, hguard⟩ := makeGuard G c hμ (pastSet g ∪ range v)
    (boundUnion hμ hU (mk_range_le.trans (hc r)))
  -- Choose the new list, observing the pattern separately at each block.
  have poss (d : D r) : ∃ t, Allowed g v d t :=
    ⟨⟨fun _ => ∅, fun _ => none⟩, available_empty G c ext, fun _ h => (h rfl).elim⟩
  obtain ⟨book, ok, pivot, hm⟩ := diagonal_list large (Allowed g v) poss (fun t => t.label r)
    (fun t i k => t.pat (v (i, k)))
  have hs (d : D r) (y : V) (hy : (book d).pat y ≠ none) : y ∈ B := by
    apply hguard.1
    rcases (ok d).2 y hy with h | ⟨s, hsr, h⟩
    · exact Or.inr (slice_range h)
    · exact Or.inl (mem_pastSet hsr (slice_range h))
  let w : Row D G c (capacity μ) r := {
    place := v, book := book, pivot := pivot, ban := B, small := hB,
    inside := subset_union_right.trans hguard.1, inj := vinj, indep := vind,
    available := fun d => (ok d).1, supported := hs }
  refine ⟨w, vfresh, vcopy, hguard, ok, ?_⟩
  intro t ht
  obtain ⟨i, e, hi, he⟩ := hm t ht
  exact ⟨i, e, hi, congrFun he⟩

theorem makeRows [WellFoundedLT R] (hμ : ℵ₀ ≤ μ) (hr : #R ≤ μ)
    (hc : ∀ s, #(Cell D s) ≤ μ) (ext : ExtensionProperty G (capacity μ))
    (large : ∀ r (f : D r → Slot D r → Option ℕ), ¬Function.Injective f) :
    ∃ w : ∀ r, Row D G c (capacity μ) r, ∀ r, Follows (fun s _ => w s) (w r) :=
  earlierChoice (T := Row D G c (capacity μ)) (fun _ => Follows)
    (fun r => makeRow hμ hr hc ext (large r))

end Erdos595
