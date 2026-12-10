import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Set.Function

/-!
# A unique-decoding lemma for the random-permutation tree scan

Slots have parent and child labels. Immediately before the displayed image of a child,
place a block of vertices not adjacent to its parent. If the parent labels are available
in scan order and each displayed child is adjacent to its parent, the linear order
recovers all block boundaries, all displayed labels, and the unrestricted suffix.
No decidability, simple-graph, or finiteness assumptions are needed for this lemma.
-/

namespace Erdos548.Scan.Block

variable {α ι V : Type*}

/-- Parent labels available initially are in `known`. A slot makes its child available. -/
def Access (p c : ι → α) : Set α → List ι → Prop
  | _, [] => True
  | known, t :: ts => p t ∈ known ∧ Access p c (insert (c t) known) ts

/-- Pack the block and accepted child at each slot, and append `W` unchanged. -/
def pack (ts : List ι) (c : ι → α) (x : α → V) (B : ι → List V) (W : List V) : List V :=
  match ts with
  | [] => W
  | t :: us => B t ++ x (c t) :: pack us c x B W

/-- The ordinary greedy acceptance and rejection predicates, read as a certificate. -/
def Sound (rel : V → V → Prop) (ts : List ι) (p c : ι → α) (x : α → V)
    (B : ι → List V) : Prop :=
  ∀ t ∈ ts, rel (x (p t)) (x (c t)) ∧ ∀ b ∈ B t, ¬ rel (x (p t)) b

/-- A rejection run ending at its first success has only one parse. -/
theorem first_sep (P : V → Prop) {B C W U : List V} {a b : V}
    (hB : ∀ v ∈ B, ¬ P v) (hC : ∀ v ∈ C, ¬ P v) (ha : P a) (hb : P b)
    (h : B ++ a :: W = C ++ b :: U) : B = C ∧ a = b ∧ W = U := by
  induction B generalizing C with
  | nil =>
    cases C with
    | nil => exact ⟨rfl, List.cons.inj h⟩
    | cons d ds =>
      have had : a = d := (List.cons.inj h).1
      exact (hC d (List.mem_cons_self ..) (had ▸ ha)).elim
  | cons e es ih =>
    cases C with
    | nil =>
      have heb : e = b := (List.cons.inj h).1
      exact (hB e (List.mem_cons_self ..) (heb ▸ hb)).elim
    | cons d ds =>
      obtain ⟨rfl, heq⟩ := List.cons.inj h
      obtain ⟨hBC, he, hWU⟩ := ih (C := ds)
        (fun v hv => hB v (List.mem_cons_of_mem _ hv))
        (fun v hv => hC v (List.mem_cons_of_mem _ hv)) heq
      exact ⟨congrArg (List.cons e) hBC, he, hWU⟩

/-- Once the initially known labels agree, the packed list determines the suffix,
all displayed children, and every rejection block. -/
theorem pack_decode (rel : V → V → Prop) {ts : List ι} {p c : ι → α}
    {known : Set α} {x y : α → V} {B C : ι → List V} {W U : List V}
    (hord : Access p c known ts) (hknown : Set.EqOn x y known)
    (hx : Sound rel ts p c x B) (hy : Sound rel ts p c y C)
    (hpack : pack ts c x B W = pack ts c y C U) :
    W = U ∧ ∀ t ∈ ts, x (c t) = y (c t) ∧ B t = C t := by
  induction ts generalizing known with
  | nil => exact ⟨hpack, by simp⟩
  | cons t ts ih =>
    obtain ⟨hpar, htl⟩ := hord
    have hpx := hknown hpar
    obtain ⟨hacc, hrej⟩ := hx t (List.mem_cons_self ..)
    obtain ⟨hacc', hrej'⟩ := hy t (List.mem_cons_self ..)
    rw [← hpx] at hacc' hrej'
    obtain ⟨hBC, hc, hW⟩ := first_sep _ hrej hrej' hacc hacc' hpack
    have hknow' : Set.EqOn x y (insert (c t) known) := by
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | h
      · exact hc
      · exact hknown h
    obtain ⟨htail, hrest⟩ := ih htl hknow'
      (fun s hs => hx s (List.mem_cons_of_mem _ hs))
      (fun s hs => hy s (List.mem_cons_of_mem _ hs)) hW
    refine ⟨htail, fun s hs => ?_⟩
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact ⟨hc, hBC⟩
    · exact hrest s hs'

/-- Root-prefixed version: everything in the displayed stream of anchors is recovered. -/
theorem root_pack_decode (rel : V → V → Prop) {ts : List ι} {r : α} {p c : ι → α}
    {x y : α → V} {B C : ι → List V} {W U : List V}
    (hord : Access p c {r} ts) (hx : Sound rel ts p c x B) (hy : Sound rel ts p c y C)
    (h : x r :: pack ts c x B W = y r :: pack ts c y C U) :
    W = U ∧ Set.EqOn x y {a | a ∈ r :: ts.map c} ∧ ∀ t ∈ ts, B t = C t := by
  obtain ⟨hr, hpack⟩ := List.cons.inj h
  have hknown : Set.EqOn x y {r} := by simpa using hr
  obtain ⟨hW, hrest⟩ := pack_decode rel hord hknown hx hy hpack
  refine ⟨hW, ?_, fun t ht => (hrest t ht).2⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha'
  · exact hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha'
    exact (hrest t ht).1

/-- Packing interleaved blocks is a permutation of the concatenation of all child
images, all rejected blocks, and the suffix. -/
theorem pack_perm (ts : List ι) (c : ι → α) (x : α → V) (B : ι → List V) (W : List V) :
    (pack ts c x B W).Perm ((ts.map (x ∘ c)) ++ (ts.flatMap B ++ W)) := by
  induction ts with
  | nil => simp [pack]
  | cons t ts ih =>
    simp only [pack, List.map_cons, List.flatMap_cons, List.cons_append, Function.comp_apply]
    apply List.Perm.trans List.perm_middle
    apply List.Perm.cons
    refine (List.Perm.append_left _ ih).trans ?_
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁ := B t) (l₂ := ts.map (x ∘ c))).append_right (ts.flatMap B ++ W)

/-- Reorder rejection blocks and anchor labels independently: the whole order remains
a permutation. There is no adjacency assumption here. Old and new slot types may differ. -/
theorem repack_perm {κ : Type*} (old : List ι) (new : List κ)
    (a z : α) (c : ι → α) (d : κ → α) (x : α → V) (B : ι → List V)
    (C : κ → List V) (W : List V)
    (hnodes : (a :: old.map c).Perm (z :: new.map d))
    (hblocks : (old.map B).Perm (new.map C)) :
    (x a :: pack old c x B W).Perm (x z :: pack new d x C W) := by
  apply ((pack_perm old c x B W).cons (x a)).trans
  apply List.Perm.trans _ ((pack_perm new d x C W).cons (x z)).symm
  have hw := hblocks.flatten.append_right W
  have hn := hnodes.map x
  simpa only [List.map_cons, List.map_map, List.flatMap_def, List.cons_append] using hn.append hw

/-- Appending a slot is legal if its parent was initially available or occurred as an
already displayed child. This is convenient with a schedule built by `snoc`. -/
theorem access_snoc {ts : List ι} {p c : ι → α} {known : Set α}
    (h : Access p c known ts) (t : ι) (ht : p t ∈ known ∨ p t ∈ ts.map c) :
    Access p c known (ts ++ [t]) := by
  induction ts generalizing known with
  | nil =>
    simp only [List.map_nil, List.not_mem_nil, or_false] at ht
    exact ⟨ht, trivial⟩
  | cons u us ih =>
    refine ⟨h.1, ih h.2 ?_⟩
    rcases ht with h0 | h0
    · exact Or.inl (Set.mem_insert_of_mem _ h0)
    · rcases List.mem_cons.mp h0 with hp | hp
      · exact Or.inl (Set.mem_insert_iff.mpr (Or.inl hp))
      · exact Or.inr hp

/-- The packed word only reads children and blocks at the slots in its list. -/
theorem pack_congr {ts : List ι} {c : ι → α} {x y : α → V} {B C : ι → List V}
    (W : List V) (h : ∀ t ∈ ts, x (c t) = y (c t) ∧ B t = C t) :
    pack ts c x B W = pack ts c y C W := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨hc, hb⟩ := h t (List.mem_cons_self ..)
    simp only [pack, hc, hb, ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]

/-- The precise injectivity transfer for the counting argument. An old marked word is
repacked in a new order, each new slot `u` reading old rejection block `f u`. Equal
new words force equal old words AND equal marks. Thus a choice of repacking is enough:
the old presentation need not have been uniquely chosen when defining the map. -/
theorem marked_eq_of_repack_eq {κ : Type*} (rel : V → V → Prop)
    {old : List ι} {new : List κ} {a z w : α} {oldChild : ι → α}
    {p c : κ → α} {f : κ → ι} {x y : α → V} {B C : ι → List V} {W U : List V}
    (hord : Access p c {z} new)
    (hlabs : ∀ l ∈ a :: old.map oldChild, l ∈ z :: new.map c)
    (hmark : w ∈ z :: new.map c) (hslots : ∀ t ∈ old, ∃ u ∈ new, f u = t)
    (hx : Sound rel new p c x (B ∘ f)) (hy : Sound rel new p c y (C ∘ f))
    (h : x z :: pack new c x (B ∘ f) W = y z :: pack new c y (C ∘ f) U) :
    (x a :: pack old oldChild x B W, x w) = (y a :: pack old oldChild y C U, y w) := by
  obtain ⟨rfl, heqlab, heqslot⟩ := root_pack_decode rel hord hx hy h
  have hroot := heqlab (hlabs _ (List.mem_cons_self ..))
  have hhead := heqlab hmark
  have hpack : pack old oldChild x B W = pack old oldChild y C W := by
    refine pack_congr _ (fun t ht => ⟨?_, ?_⟩)
    · exact heqlab (hlabs _ (List.mem_cons_of_mem _ (List.mem_map_of_mem ht)))
    · obtain ⟨u, hu, rfl⟩ := hslots t ht
      exact heqslot u hu
  rw [hroot, hhead, hpack]

end Erdos548.Scan.Block
