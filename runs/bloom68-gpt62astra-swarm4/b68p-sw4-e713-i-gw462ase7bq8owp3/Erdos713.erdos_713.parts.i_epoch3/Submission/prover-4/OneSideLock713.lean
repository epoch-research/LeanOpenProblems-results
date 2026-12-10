import Submission.FamilyExt713

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Actual one-sided split-Fano detector (five slots)
No target graph is assumed bipartite or sorted. `blow B t` is the ordinary graph
on `V × Fin t`; all injectivity conclusions refer to physical, untyped vertices. -/
namespace Erdos713.OneSide

open SimpleGraph Finset Polarity
abbrev Port := Fin 4
abbrev Page := Bool × Fin 4
abbrev P := Point ⊕ (Line × Fin 4)
abbrev L := Line ⊕ Fin 4
abbrev SVertex := P ⊕ L
abbrev Spoke := P × Port

/-- A new point `(i,j)` is joined to old line `i` and anchor `j` only. -/
def inc : P → L → Prop
  | .inl p, .inl l => p ∈ column l
  | .inl _, .inr _ => False
  | .inr (l,_), .inl m => l = m
  | .inr (_,j), .inr k => j = k
instance : DecidableRel inc := by
  rintro (p|⟨l,j⟩) (m|k) <;> unfold inc <;> infer_instance

def skeleton : SimpleGraph SVertex where
  Adj
    | .inl p, .inr l => inc p l
    | .inr l, .inl p => inc p l
    | _, _ => False
  symm := ⟨by rintro (_|_) (_|_) h <;> exact h⟩
  loopless := ⟨by rintro (_|_) <;> exact id⟩

/-- Assign incidences to distinct ports. Unused ports retain their square and book. -/
def oldSlot : Point → Port → Option Line
  | .o => ![some .A, some .B, some .C, none]
  | .x1 => ![some .A, some .L11, some .L12, none]
  | .x2 => ![some .A, some .L21, some .L22, none]
  | .y1 => ![some .B, some .L11, some .L21, none]
  | .y2 => ![some .B, some .L12, some .L22, none]
  | .a => ![some .C, some .L11, none, none]
  | .b => ![some .C, some .L12, some .L21, none]
  | .c => ![some .C, some .L22, none, none]

def slot : P → Port → Option L
  | .inl p, i => (oldSlot p i).map Sum.inl
  | .inr (l,j), i => ![some (.inl l), some (.inr j), none, none] i

theorem inc_iff_has_slot : ∀ p l, inc p l ↔ ∃ i, slot p i = some l := by decide

inductive BookRole where
  | x | y | w | a (i : Page) | b (i : Page)
  deriving DecidableEq, Fintype
inductive Role where
  | line (l : L)
  | root (p : P) (i : Option Port)
  | gadget (s : Spoke) (b : BookRole)
  deriving DecidableEq, Fintype

def bookArc : BookRole → BookRole → Prop
  | .x, .w | .x, .a _ | .b _, .w => True
  | .a i, .b j => i = j
  | _, _ => False

def arc : Role → Role → Prop
  | .line l, .root p (some i) => slot p i = some l
  | .root p o, .gadget (q,i) b =>
      p = q ∧ (o = none ∨ o = some i) ∧ (b = .x ∨ b = .y)
  | .gadget s a, .gadget t b => s = t ∧ bookArc a b
  | _, _ => False
instance : DecidableRel bookArc := by
  rintro ⟨⟩ ⟨⟩ <;> unfold bookArc <;> infer_instance
instance : DecidableRel arc := by
  rintro (l|⟨p,o⟩|⟨⟨p,i⟩,b⟩) (l'|⟨q,o'⟩|⟨⟨q,j⟩,b'⟩) <;> (try cases o') <;> unfold arc <;> infer_instance

def color : Role → Fin 2
  | .line _ | .gadget _ .x | .gadget _ .y | .gadget _ (.b _) => 1
  | _ => 0

theorem color_arc {u v : Role} (h : arc u v) : color u ≠ color v := by
  rcases u with l|⟨p,o⟩|⟨s,b⟩ <;> rcases v with m|⟨q,o'⟩|⟨t,b'⟩
    <;> (try cases o') <;> (try cases b) <;> (try cases b') <;> simp_all [arc, color, bookArc]

def F : SimpleGraph Role where
  Adj u v := arc u v ∨ arc v u
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => (color_arc (h.elim id id)) rfl⟩
instance : DecidableRel F.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem bipartite : F.IsBipartite :=
  ⟨⟨color, fun h => h.elim color_arc (fun hvu => (color_arc hvu).symm)⟩⟩

def original : Copy H skeleton where
  toHom := ⟨Sum.map Sum.inl Sum.inl, by rintro (p|l) (q|m) h <;> exact h⟩
  injective' := by rintro (p|l) (q|m) h <;> simp_all

/-- Ordinary uniform independent-set blowup. -/
def blow {V : Type*} (B : SimpleGraph V) (t : ℕ) : SimpleGraph (V × Fin t) := B.comap Prod.fst
variable {V : Type*} {B : SimpleGraph V}

private theorem slot_cap {I A : Type*} [Fintype I] {t : ℕ} (f : A ↪ V × Fin t)
    (g : I ↪ A) (C : Finset V) (hn : ∀ i, (f (g i)).1 ∈ C) :
    Fintype.card I ≤ C.card * t := by
  let e (i : I) : ↥C × Fin t := ((⟨(f (g i)).1, hn i⟩ : {v : V // v ∈ C}), (f (g i)).2)
  have he : Function.Injective e := fun i j hij =>
    g.injective (f.injective (Prod.ext (congrArg (fun a : ↥C × Fin t => a.1.1) hij) (congrArg (fun a : ↥C × Fin t => a.2) hij)))
  simpa using Fintype.card_le_of_injective e he

def shadow (f : Copy F (blow B 5)) (v : Role) : V := (f v).1
variable (f : Copy F (blow B 5))

private theorem sh_arc {u v : Role} (h : arc u v) : B.Adj (shadow f u) (shadow f v) :=
  f.toHom.map_rel (show F.Adj u v from Or.inl h)

inductive EndTag where | x | y | w deriving DecidableEq
instance : Fintype EndTag := ⟨{.x,.y,.w}, by rintro ⟨⟩ <;> decide⟩

private def sample (s : Spoke) (useA : Page → Prop) [DecidablePred useA] :
    Page ⊕ EndTag ↪ Role where
  toFun
    | .inl i => if useA i then .gadget s (.a i) else .gadget s (.b i)
    | .inr .x => .gadget s .x
    | .inr .y => .gadget s .y
    | .inr .w => .gadget s .w
  inj' := by
    rintro (i|a) (j|b) heq <;> (try cases a) <;> (try cases b) <;> dsimp at heq
      <;> (try split_ifs at heq) <;> simp_all

/-- Eight disjoint pages exhaust both endpoint fibers. -/
theorem lock_xy (hB : CodegUnique B) (s : Spoke) :
    shadow f (.gadget s .y) ≠ shadow f (.gadget s .x) := by
  classical
  let g := fun b => shadow f (.gadget s b)
  let A := fun i => g (.a i) = g .w
  have hxw : B.Adj (g .x) (g .w) := sh_arc f (show arc _ _ from ⟨rfl, trivial⟩)
  have page (i : Page) (h : ¬A i) : g (.b i) = g .x := by
    have hxa : B.Adj (g .x) (g (.a i)) := sh_arc f (show arc _ _ from ⟨rfl, trivial⟩)
    have hab : B.Adj (g (.a i)) (g (.b i)) := sh_arc f (show arc _ _ from ⟨rfl, rfl⟩)
    have hbw : B.Adj (g (.b i)) (g .w) := sh_arc f (show arc _ _ from ⟨rfl, trivial⟩)
    exact hB h hab hbw.symm hxa.symm hxw.symm
  intro hy
  have hm (i : Page ⊕ EndTag) :
      (f ((sample s A) i)).1 ∈ ({g .x, g .w} : Finset V) := by
    rcases i with i|a <;> try cases a
    · by_cases h : A i
      · change (f (if A i then .gadget s (.a i) else .gadget s (.b i))).1 ∈ _
        rw [if_pos h]; exact mem_insert_of_mem (mem_singleton.mpr h)
      · change (f (if A i then .gadget s (.a i) else .gadget s (.b i))).1 ∈ _
        rw [if_neg h]; exact mem_insert.mpr (Or.inl (page i h))
    · exact mem_insert_self ..
    · apply mem_insert.mpr; exact Or.inl hy
    · exact mem_insert_of_mem (mem_singleton_self _)
  have hcap := slot_cap f.toEmbedding (sample s A) {g .x, g .w} hm
  have hcard : ({g .x, g .w} : Finset V).card ≤ 2 := card_le_two
  have hc11 : Fintype.card (Page ⊕ EndTag) = 11 := by decide
  rw [hc11] at hcap
  omega

def hub (p : P) := shadow f (.root p none)
def ln (l : L) := shadow f (.line l)

theorem root_eq (hB : CodegUnique B) (p : P) (o : Option Port) :
    shadow f (.root p o) = hub f p := by
  rcases o with _|i
  · rfl
  let s : Spoke := (p,i)
  have hxu : B.Adj (shadow f (.root p (some i))) (shadow f (.gadget s .x)) :=
    sh_arc f (show arc _ _ from ⟨rfl, Or.inr rfl, Or.inl rfl⟩)
  have hyu : B.Adj (shadow f (.root p (some i))) (shadow f (.gadget s .y)) :=
    sh_arc f (show arc _ _ from ⟨rfl, Or.inr rfl, Or.inr rfl⟩)
  have hxh : B.Adj (hub f p) (shadow f (.gadget s .x)) :=
    sh_arc f (show arc _ _ from ⟨rfl, Or.inl rfl, Or.inl rfl⟩)
  have hyh : B.Adj (hub f p) (shadow f (.gadget s .y)) :=
    sh_arc f (show arc _ _ from ⟨rfl, Or.inl rfl, Or.inr rfl⟩)
  exact hB (lock_xy f hB s) hyu.symm hxu.symm hyh.symm hxh.symm

/-- The five roots over one point use its *entire* fiber, precluding
cross-sort identifications even when the base itself has no sorts. -/
theorem only_roots (hB : CodegUnique B) {p : P} {v : Role} (hv : shadow f v = hub f p) :
    ∃ i, v = .root p i := by
  let tag (i : Option Port) := (f (.root p i)).2
  have hi : Function.Injective tag := by
    intro i j heq
    exact (Role.root.inj (f.injective (Prod.ext ((root_eq f hB p i).trans (root_eq f hB p j).symm) heq))).2
  have hs := ((Fintype.bijective_iff_injective_and_card tag).2 ⟨hi, by decide⟩).2
  obtain ⟨i, ht⟩ := hs (f v).2
  exact ⟨i, f.injective (Prod.ext (hv.trans (root_eq f hB p i).symm) ht.symm)⟩

theorem hub_inj (hB : CodegUnique B) : Function.Injective (hub f) := by
  intro p q heq
  obtain ⟨i,hi⟩ := only_roots f hB (p := q) (v := .root p none) heq
  exact (Role.root.inj hi).1

theorem line_ne_hub (hB : CodegUnique B) (l : L) (p : P) : ln f l ≠ hub f p := by
  intro h
  obtain ⟨i,h'⟩ := only_roots f hB (p := p) (v := .line l) h
  cases h'

theorem inc_adj (hB : CodegUnique B) {p : P} {l : L} (h : inc p l) :
    B.Adj (ln f l) (hub f p) := by
  obtain ⟨i, hi⟩ := (inc_iff_has_slot p l).mp h
  rw [←root_eq f hB p (some i)]
  exact sh_arc f (show arc (.line l) (.root p (some i)) from hi)

private theorem priv_old (hB : CodegUnique B) (i : Line) (j : Fin 4) :
    B.Adj (ln f (.inl i)) (hub f (.inr (i,j))) := inc_adj f hB rfl
private theorem priv_anchor (hB : CodegUnique B) (i : Line) (j : Fin 4) :
    B.Adj (ln f (.inr j)) (hub f (.inr (i,j))) := inc_adj f hB rfl

private def six (i k : Line) (h : i ≠ k) : Fin 4 ⊕ Bool ↪ Role where
  toFun
    | .inl j => .line (.inr j)
    | .inr false => .line (.inl i)
    | .inr true => .line (.inl k)
  inj' := by rintro (a|b) (c|d) he <;> (try cases b) <;> (try cases d) <;> simp_all [Ne.symm h]

theorem old_inj (hB : CodegUnique B) : Function.Injective (fun i : Line => ln f (.inl i)) := by
  classical
  intro i k heq
  change ln f (.inl i) = ln f (.inl k) at heq
  by_contra h
  have anchor (j : Fin 4) : ln f (.inr j) = ln f (.inl i) := by
    by_contra hn
    have hb := priv_old f hB k j
    rw [←heq] at hb
    have hc := hub_inj f hB (hB hn (priv_anchor f hB i j) (priv_old f hB i j) (priv_anchor f hB k j) hb)
    exact h (Prod.mk.inj (Sum.inr.inj hc)).1
  have hm (u : Fin 4 ⊕ Bool) : (f ((six i k h) u)).1 ∈ ({ln f (.inl i)} : Finset V) := by
    apply mem_singleton.mpr
    rcases u with j|b <;> try cases b
    · exact anchor j
    · rfl
    · exact heq.symm
  have hc := slot_cap f.toEmbedding (six i k h) {ln f (.inl i)} hm
  simp at hc

private theorem anchor_inj (hB : CodegUnique B) : Function.Injective (fun j : Fin 4 => ln f (.inr j)) := by
  intro j k heq
  change ln f (.inr j) = ln f (.inr k) at heq
  by_contra h
  have old (i : Line) : ln f (.inl i) = ln f (.inr j) := by
    by_contra hn
    have hb := priv_anchor f hB i k
    rw [←heq] at hb
    have hc := hub_inj f hB (hB hn (priv_old f hB i j) (priv_anchor f hB i j) (priv_old f hB i k) hb)
    exact h (Prod.mk.inj (Sum.inr.inj hc)).2
  exact (by decide : Line.A ≠ .B) (old_inj f hB ((old .A).trans (old .B).symm))

private theorem old_ne_anchor (hB : CodegUnique B) (i : Line) (j : Fin 4) : ln f (.inl i) ≠ ln f (.inr j) := by
  have hex : ∀ i : Line, ∃ h, i ≠ h ∧ ∃ p, p ∈ column i ∧ p ∈ column h := by decide
  obtain ⟨k,hik,p,hpi,hpk⟩ := hex i
  intro hi
  have hb := priv_anchor f hB k j
  rw [←hi] at hb
  have hc := hub_inj f hB (hB ((old_inj f hB).ne hik)
    (inc_adj f hB (p := .inl p) (l := .inl i) hpi)
    (inc_adj f hB (p := .inl p) (l := .inl k) hpk) hb (priv_old f hB k j))
  contradiction

theorem line_inj (hB : CodegUnique B) : Function.Injective (ln f) := by
  rintro (i|j) (k|m) he
  · exact congrArg Sum.inl (old_inj f hB he)
  · exact ((old_ne_anchor f hB i m) he).elim
  · exact ((old_ne_anchor f hB k j) he.symm).elim
  · exact congrArg Sum.inr (anchor_inj f hB he)

/-- Forward direction is an injective ordinary copy on *all* original and anchor labels. -/
def projectSkeleton (hB : CodegUnique B) : Copy skeleton B where
  toHom := ⟨Sum.elim (hub f) (ln f), by
    rintro (p|l) (q|m) h
    · exact False.elim h
    · exact (inc_adj f hB h).symm
    · exact inc_adj f hB h
    · exact False.elim h⟩
  injective' := by
    rintro (p|l) (q|m) he
    · exact congrArg Sum.inl (hub_inj f hB he)
    · exact ((line_ne_hub f hB m p) he.symm).elim
    · exact ((line_ne_hub f hB l q) he).elim
    · exact congrArg Sum.inr (line_inj f hB he)

def projectOriginal (hB : CodegUnique B) : Copy H B := (projectSkeleton f hB).comp original

theorem free_blow (hB : CodegUnique B) (hS : H.Free B) : F.Free (blow B 5) :=
  fun ⟨f⟩ => hS ⟨projectOriginal f hB⟩

theorem free_even (K : Type*) [Field K] [CharP K 2] : F.Free (blow (polarity K) 5) :=
  free_blow (FamilyExt.polarity_codegUnique K) (polarity_free K)

end Erdos713.OneSide
