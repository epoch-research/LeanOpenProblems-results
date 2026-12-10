import Submission.Basic184

/-!
# A linear bound for path partitions

We use nonempty simple words, temporarily allowing a one-vertex word (with
no edges and two coincident ends). The main operation adds an unused edge
`bv`, transferring one end from `v` to `b` without increasing the number
of words. Cut the words meeting `b` into arms. An arm with outer end `x`
and inner neighbor `y` can be reversed: it trades `by` for `bx` and `x`
for `y` as an end. All the inner neighbors are distinct. Starting at `v`,
these trades therefore lead to an end of a word missing `b`, which can just
be extended. Both arms of the same word may be reversed independently.

This transfer is the no-passing-neighbor case of Fan's addibility lemma
(see Botler and Sambinelli, *Towards Gallai's path decomposition conjecture*,
arXiv:1911.04546, section “Technical Lemmas”). We prove it here for words,
including singleton words.

In the edge induction we keep an end at every vertex and an extra end at
a prescribed vertex `t`. If `t` has an edge `tv`, delete that edge, request
the extra end at `v` recursively, and transfer it to `t` when putting `tv`
back. Isolated vertices keep both ends of their singleton words. The empty
graph starts with one such word per vertex; at the end the singleton words
can be discarded, leaving at most `U.card` nontrivial paths.
-/

namespace EG184
namespace PathPacking

variable {V : Type*}

private abbrev foot (p : List V) : Multiset (Sym2 V) := edges p

/-- Count the two ends with multiplicity, also on a one-vertex word. -/
private def tips (p : List V) : Multiset V :=
  (p.head?.toList : Multiset V) + (p.getLast?.toList : Multiset V)

private abbrev feet (D : Multiset (List V)) := D.bind (@foot V)
private abbrev ends (D : Multiset (List V)) := D.bind (@tips V)
private def simple (p : List V) := p.Nodup ∧ p ≠ []

private theorem foot_cons (a b : V) (l : List V) :
    foot (a :: b :: l) = {s(a,b)} + foot (b :: l) := by
  rw [Multiset.singleton_add]; rfl

private theorem foot_split (l : List V) (b : V) (r : List V) :
    foot (l ++ b :: r) = foot (l ++ [b]) + foot (b :: r) := by
  induction l with
  | nil => simp [foot, edges]
  | cons a l ih =>
    cases l with
    | nil => simp [foot, edges, Multiset.singleton_add]
    | cons c l => simp only [List.cons_append, foot_cons] at ih ⊢; rw [ih, add_assoc]

private theorem foot_snoc {l : List V} (hl : l ≠ []) (b : V) :
    foot (l ++ [b]) = foot l + {s(b,l.getLastD b)} := by
  obtain ⟨r, z, rfl⟩ := (List.eq_nil_or_concat' l).resolve_left hl
  simpa only [List.append_assoc, List.singleton_append, List.getLastD_concat] using
    (foot_split r z [b]).trans (by rw [foot_cons, show foot [b] = 0 from rfl, add_zero,
      Sym2.eq_swap (a := z) (b := b)])

private theorem foot_reverse (p : List V) : foot p.reverse = foot p := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [List.reverse_cons, foot_snoc (by simp), ih, foot_cons]
      simp [add_comm]

private theorem tips_reverse (p : List V) : tips p.reverse = tips p := by simp [tips, add_comm]

/-- Outer tip of an arm. An empty arm contributes the pivot itself as a tip. -/
private abbrev outer (b : V) (l : List V) := l.headD b
private abbrev inner (b : V) (l : List V) := l.getLastD b
private abbrev star (b : V) (X : Multiset V) : Multiset (Sym2 V) := X.map (fun y => s(b,y))
private abbrev src (M : Multiset (V × V)) := M.map Prod.fst
private abbrev dst (M : Multiset (V × V)) := M.map Prod.snd
open scoped Classical in
private noncomputable abbrev sel (S : Finset V) (M : Multiset (V × V)) :=
  M.filter (fun c => c.2 ∈ S)

open scoped Classical in
private noncomputable def arc (b : V) (l : List V) : Multiset (V × V) :=
  if l = [] then 0 else {(outer b l, inner b l)}

open scoped Classical in
private noncomputable def turn (b : V) (S : Finset V) (l : List V) : List V :=
  if inner b l ∈ S then l.reverse else l

private theorem turn_perm (b : V) (S : Finset V) (l : List V) : (turn b S l).Perm l := by
  unfold turn; split <;> simp

private theorem leg_inner (b : V) (l : List V) :
    star b (dst (arc b l)) ≤ foot (l ++ [b]) := by
  by_cases h : l = []
  · simp [h, arc]
  · rw [foot_snoc h]; simp [arc, h, star, dst]

private theorem leg_edges (b : V) (S : Finset V) (l : List V) :
    foot (turn b S l ++ [b]) + star b (dst (sel S (arc b l))) =
      foot (l ++ [b]) + star b (src (sel S (arc b l))) := by
  by_cases hn : l = []
  · simp [hn, arc, turn]
  by_cases h : inner b l ∈ S
  · simp only [turn, arc, if_neg hn, sel, Multiset.filter_singleton, if_pos h,
      dst, src, star, Multiset.map_singleton]
    rw [foot_snoc (List.reverse_ne_nil_iff.mpr hn), foot_snoc hn, foot_reverse]
    simp [outer, inner, add_right_comm]
  · simp only [turn, arc, if_neg hn, sel, Multiset.filter_singleton,
      if_neg h, src, dst, star, Multiset.empty_eq_zero, Multiset.map_zero]

private theorem leg_tips (b : V) (S : Finset V) (l : List V) :
    {outer b (turn b S l)} + src (sel S (arc b l)) =
      {outer b l} + dst (sel S (arc b l)) := by
  by_cases hn : l = []
  · simp [hn, turn, arc, sel, dst, src, outer]
  by_cases h : inner b l ∈ S
  · simp only [turn, arc, if_neg hn, sel, Multiset.filter_singleton, if_pos h,
      dst, src, Multiset.map_singleton]; simp [outer, inner, add_comm]
  · simp only [turn, arc, if_neg hn, sel, Multiset.filter_singleton,
      if_neg h, src, dst, Multiset.empty_eq_zero, Multiset.map_zero]

/-- Encoding a word relative to a pivot. Arms are stored from the outside in. -/
private inductive Form (b : V) where
  | away (p : List V) (h : b ∉ p)
  | hit (l r : List V)

private def word {b : V} : Form b → List V
  | .away p _ => p
  | .hit l r => l ++ b :: r.reverse

private theorem exists_forms (b : V) (D : Multiset (List V)) :
    ∃ A : Multiset (Form b), A.map word = D := by
  induction D using Multiset.induction with
  | empty => exact ⟨0, rfl⟩
  | cons p D ih =>
    obtain ⟨A, rfl⟩ := ih
    suffices ∃ q : Form b, word q = p by
      obtain ⟨q, rfl⟩ := this
      exact ⟨q ::ₘ A, Multiset.map_cons ..⟩
    by_cases h : b ∈ p
    · obtain ⟨l, r, rfl, _⟩ := List.eq_append_cons_of_mem h
      exact ⟨.hit l r.reverse, by simp [word]⟩
    · exact ⟨.away p h, rfl⟩

private noncomputable def arcs {b : V} : Form b → Multiset (V × V)
  | .away .. => 0
  | .hit l r => arc b l + arc b r

private noncomputable def turned {b : V} (S : Finset V) : Form b → List V
  | .away p _ => p
  | .hit l r => word (.hit (b := b) (turn b S l) (turn b S r))

private theorem turned_perm {b : V} (S : Finset V) (q : Form b) : (turned S q).Perm (word q) := by
  cases q with
  | away => rfl
  | hit l r =>
    apply (turn_perm b S l).append_cons
    exact ((List.reverse_perm _).trans (turn_perm b S r)).trans (List.reverse_perm _).symm

private theorem hit_foot (b : V) (l r : List V) :
    foot (word (.hit (b := b) l r)) = foot (l ++ [b]) + foot (r ++ [b]) := by
  rw [word, foot_split, ← foot_reverse (b :: r.reverse)]
  simp

private theorem hit_tips (b : V) (l r : List V) :
    tips (word (.hit (b := b) l r)) = {outer b l} + {outer b r} := by
  simp only [word, tips, outer, List.head?_append, List.head?_cons, Option.or_some,
    Option.toList_some, List.headD_eq_head?_getD, Multiset.coe_singleton]
  congr 1
  cases r <;> simp [← List.head?_reverse]

private theorem form_inner {b : V} (q : Form b) : star b (dst (arcs q)) ≤ foot (word q) := by
  cases q with
  | away => simp [arcs, dst, star]
  | hit l r => simpa only [arcs, hit_foot, dst, star, Multiset.map_add] using
      add_le_add (leg_inner b l) (leg_inner b r)

private theorem form_edges {b : V} (S : Finset V) (q : Form b) :
    foot (turned S q) + star b (dst (sel S (arcs q))) =
      foot (word q) + star b (src (sel S (arcs q))) := by
  cases q with
  | away => simp [arcs, turned, word, sel, star, dst, src]
  | hit l r =>
    simpa only [turned, hit_foot, arcs, sel, Multiset.filter_add, dst, src, star,
      Multiset.map_add, add_add_add_comm (foot _) (foot _) _ _] using
      congrArg₂ (· + ·) (leg_edges b S l) (leg_edges b S r)

private theorem form_tips {b : V} (S : Finset V) (q : Form b) :
    tips (turned S q) + src (sel S (arcs q)) = tips (word q) + dst (sel S (arcs q)) := by
  cases q with
  | away => simp [arcs, turned, word, sel, src, dst]
  | hit l r =>
    simp only [turned, hit_tips, arcs, sel, Multiset.filter_add, src, dst, Multiset.map_add]
    simpa only [src, dst, sel, add_add_add_comm ({_} : Multiset V) _ ({_} : Multiset V) _] using
      congrArg₂ (· + ·) (leg_tips b S l) (leg_tips b S r)

private theorem all_inner {b : V} (A : Multiset (Form b)) :
    star b (dst (A.bind arcs)) ≤ feet (A.map word) := by
  induction A using Multiset.induction with
  | empty => simp [dst, star, feet]
  | cons q A ih =>
    simpa only [Multiset.cons_bind, dst, star, Multiset.map_add, Multiset.map_cons, feet] using
      add_le_add (form_inner q) ih

private theorem all_edges {b : V} (S : Finset V) (A : Multiset (Form b)) :
    feet (A.map (turned S)) + star b (dst (sel S (A.bind arcs))) =
      feet (A.map word) + star b (src (sel S (A.bind arcs))) := by
  simp only [feet, Multiset.bind_map, star, src, dst, sel, Multiset.filter_bind,
    Multiset.map_bind, ← Multiset.bind_add]
  exact Multiset.bind_congr fun q _ => form_edges S q

private theorem all_tips {b : V} (S : Finset V) (A : Multiset (Form b)) :
    ends (A.map (turned S)) + src (sel S (A.bind arcs)) =
      ends (A.map word) + dst (sel S (A.bind arcs)) := by
  simp only [ends, Multiset.bind_map, src, dst, sel, Multiset.filter_bind,
    Multiset.map_bind, ← Multiset.bind_add]
  exact Multiset.bind_congr fun q _ => form_tips S q

/-- Ends available to accept an edge to `b` without any further rotation. -/
private def ready {b : V} (A : Multiset (Form b)) : Set V :=
  {x | ∃ (p : List V) (h : b ∉ p), Form.away p h ∈ A ∧ x ∈ tips p}

private theorem outer_mem_src {b : V} {l : List V} (h : outer b l ≠ b) :
    outer b l ∈ src (arc b l) := by
  have hn : l ≠ [] := fun he => h (by simp [he, outer])
  simp [arc, hn, src]

private theorem ready_or_src {b x : V} (A : Multiset (Form b)) (hn : x ≠ b)
    (hx : x ∈ ends (A.map word)) : x ∈ ready A ∨ x ∈ src (A.bind arcs) := by
  rw [ends, Multiset.bind_map, Multiset.mem_bind] at hx
  obtain ⟨q, hq, hx⟩ := hx
  cases q with
  | away p h => exact Or.inl ⟨p, h, hq, hx⟩
  | hit l r =>
    right
    rw [src, Multiset.map_bind, Multiset.mem_bind]
    refine ⟨.hit l r, hq, ?_⟩
    simp only [hit_tips, Multiset.mem_add, Multiset.mem_singleton] at hx
    rw [arcs, Multiset.map_add, Multiset.mem_add]
    rcases hx with rfl | rfl
    · exact Or.inl (outer_mem_src hn)
    · exact Or.inr (outer_mem_src hn)

/-- Follow arcs out of `v` until reaching `T`. The second coordinates are
unique, and the first `v` is not a second coordinate. Removing a followed
arc therefore preserves availability at every vertex still to be visited.
The displayed identity telescopes along the resulting chain of arcs. -/
private theorem route (M : Multiset (V × V)) (T : Set V) (v : V)
    (hd : (dst M).Nodup) (hv : v ∉ dst M)
    (hc : ∀ x, x = v ∨ x ∈ dst M → x ∈ T ∨ x ∈ src M) :
    ∃ (S : Finset V) (w : V), w ∈ T ∧
      src (sel S M) + {w} = dst (sel S M) + {v} := by
  classical
  by_cases h : v ∈ T
  · exact ⟨∅, v, h, by simp [sel, src, dst]⟩
  obtain ⟨⟨x,y⟩, hp, rfl⟩ := Multiset.mem_map.mp ((hc v (Or.inl rfl)).resolve_left h)
  obtain ⟨N, rfl⟩ := Multiset.exists_cons_of_mem hp
  simp only [dst, Multiset.map_cons, Multiset.nodup_cons] at hd
  have hy : y ∉ dst N := hd.1
  have cov (z : V) (hz : z = y ∨ z ∈ dst N) : z ∈ T ∨ z ∈ src N := by
    have hm : z ∈ dst ((x,y) ::ₘ N) := by simpa only [dst, Multiset.map_cons, Multiset.mem_cons] using hz
    have hz' : z ≠ x := fun he => hv (he ▸ hm)
    simpa only [src, Multiset.map_cons, Multiset.mem_cons, hz', false_or] using hc z (Or.inr hm)
  obtain ⟨S, w, hw, he⟩ := route N T y hd.2 hy cov
  have hn : sel (insert y S) N = sel S N := by
    apply Multiset.filter_congr
    intro c hmem
    have hcy : c.2 ≠ y := fun h => hy (h ▸ Multiset.mem_map_of_mem Prod.snd hmem)
    simp [hcy]
  have hs : sel (insert y S) ((x,y) ::ₘ N) = (x,y) ::ₘ sel S N := by
    rw [sel, Multiset.filter_cons_of_pos N (show (x,y).2 ∈ insert y S by simp)]
    rw [← hn]
  refine ⟨insert y S, w, hw, ?_⟩
  rw [hs]; simp only [src, dst, ← Multiset.singleton_add, Multiset.map_add, Multiset.map_singleton]
  change {x} + src (sel S N) + {w} = {y} + dst (sel S N) + {x}
  rw [add_assoc, he]; ac_rfl
termination_by M.card
decreasing_by subst M; simp

private theorem extend_head {b w : V} {p : List V} (hh : p.head? = some w)
    (hs : simple p) (hb : b ∉ p) :
    ∃ q, simple q ∧ foot q = foot p + {s(b,w)} ∧ tips q + {w} = tips p + {b} := by
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hh
  refine ⟨b :: w :: l, ⟨List.nodup_cons.mpr ⟨hb, hs.1⟩, by simp⟩, ?_, ?_⟩
  · rw [foot_cons, add_comm]
  · simp only [tips, List.head?_cons, List.getLast?_cons_cons, Option.toList_some,
      Multiset.coe_singleton]; ac_rfl

private theorem extend_tip {b w : V} {p : List V} (hw : w ∈ tips p)
    (hs : simple p) (hb : b ∉ p) :
    ∃ q, simple q ∧ foot q = foot p + {s(b,w)} ∧ tips q + {w} = tips p + {b} := by
  have hopt {o : Option V} (h : w ∈ (o.toList : Multiset V)) : o = some w := by
    cases o <;> simp_all
  rcases Multiset.mem_add.mp hw with h | h
  · exact extend_head (hopt h) hs hb
  · have hh : p.reverse.head? = some w := by rw [List.head?_reverse]; exact hopt h
    simpa only [foot_reverse, tips_reverse] using extend_head hh
      (show simple p.reverse from ⟨by simpa using hs.1, List.reverse_ne_nil_iff.mpr hs.2⟩)
      (by simpa using hb : b ∉ p.reverse)

private theorem extend_in_family {b w : V} {D : Multiset (List V)}
    (hs : ∀ p ∈ D, simple p) {p : List V} (hp : p ∈ D) (hw : w ∈ tips p) (hb : b ∉ p) :
    ∃ F : Multiset (List V), (∀ q ∈ F, simple q) ∧ F.card = D.card ∧
      feet F = feet D + {s(b,w)} ∧ ends F + {w} = ends D + {b} := by
  obtain ⟨q, hq, he, ht⟩ := extend_tip hw (hs p hp) hb
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hp
  refine ⟨q ::ₘ R, Multiset.forall_mem_cons.mpr ⟨hq, (Multiset.forall_mem_cons.mp hs).2⟩,
    by simp, ?_, ?_⟩
  · simp only [feet, Multiset.cons_bind, he]; ac_rfl
  · simp only [ends, Multiset.cons_bind, add_right_comm _ (ends R), ht]

/-- A no-passing endpoint transfer. Only the source and the old neighbors
of the pivot need to be available as ends. -/
private theorem absorb {E : Finset (Sym2 V)} (hp : proper E) {D : Multiset (List V)}
    (he : feet D = E.val) (hs : ∀ p ∈ D, simple p) {b v : V}
    (hbv : b ≠ v) (hnew : s(b,v) ∉ E) (hv : v ∈ ends D)
    (hav : ∀ y, s(b,y) ∈ E → y ∈ ends D) :
    ∃ F : Multiset (List V), (∀ q ∈ F, simple q) ∧ F.card = D.card ∧
      feet F = feet D + {s(b,v)} ∧ ends F + {v} = ends D + {b} := by
  obtain ⟨A, rfl⟩ := exists_forms b D
  let M := A.bind arcs
  have hle : star b (dst M) ≤ E.val := (all_inner A).trans_eq he
  have hm {y : V} (hy : y ∈ dst M) : s(b,y) ∈ E :=
    Multiset.mem_of_le hle (Multiset.mem_map_of_mem _ hy)
  have hnd : (dst M).Nodup := Multiset.Nodup.of_map _ (Multiset.nodup_of_le hle E.nodup)
  obtain ⟨S, w, hw, hroute⟩ := route M (ready A) v hnd (fun hy => hnew (hm hy)) (by
    rintro x (rfl | hx)
    · exact ready_or_src A hbv.symm hv
    · have hbx := hm hx
      have hxb : x ≠ b := fun h => hp _ hbx (Sym2.mk_isDiag_iff.mpr h.symm)
      exact ready_or_src A hxb (hav x hbx))
  let Q := A.map (turned S)
  have hsimple : ∀ q ∈ Q, simple q := by
    intro q hq
    obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp hq
    have hg := hs _ (Multiset.mem_map_of_mem word hd)
    have hperm := turned_perm S d
    exact ⟨hperm.nodup_iff.mpr hg.1, fun hn => hg.2 ((hn ▸ hperm.symm).eq_nil)⟩
  obtain ⟨p, hbp, hpa, hwp⟩ := hw
  have hpQ : p ∈ Q := Multiset.mem_map_of_mem (turned S) hpa
  obtain ⟨F, hF, hcF, heF, htF⟩ := extend_in_family hsimple hpQ hwp hbp
  let X := src (sel S M)
  let Y := dst (sel S M)
  have hr : X + {w} = Y + {v} := hroute
  have hre : star b X + {s(b,w)} = star b Y + {s(b,v)} := by
    simpa only [star, Multiset.map_add, Multiset.map_singleton] using congrArg (star b) hr
  have heQ : feet Q + star b Y = feet (A.map word) + star b X := all_edges S A
  have htQ : ends Q + X = ends (A.map word) + Y := all_tips S A
  refine ⟨F, hF, by simpa [Q] using hcF, ?_, ?_⟩
  · apply add_right_cancel (b := star b Y)
    calc feet F + star b Y = (feet Q + star b Y) + {s(b,w)} := by rw [heF]; ac_rfl
      _ = feet (A.map word) + (star b X + {s(b,w)}) := by rw [heQ, add_assoc]
      _ = (feet (A.map word) + {s(b,v)}) + star b Y := by rw [hre]; ac_rfl
  · apply add_right_cancel (b := Y)
    calc ends F + {v} + Y = ends F + (Y + {v}) := by ac_rfl
      _ = (ends F + {w}) + X := by rw [← hr]; ac_rfl
      _ = (ends Q + X) + {b} := by rw [htF]; ac_rfl
      _ = (ends (A.map word) + {b}) + Y := by rw [htQ]; ac_rfl

private def idle (E : Finset (Sym2 V)) (x : V) := ∀ y, s(x,y) ∉ E

open scoped Classical in
/-- One end per vertex, with a spare at the requested vertex and at every
isolated vertex. The latter clause lets us request an isolated vertex even
while inserting edges in other components. -/
private noncomputable def stocked (U : Finset V) (E : Finset (Sym2 V)) (t : V)
    (D : Multiset (List V)) := ∀ x ∈ U, 1 ≤ (ends D).count x ∧
      (x = t ∨ idle E x → 2 ≤ (ends D).count x)

private theorem stock_transfer {U : Finset V} {E H : Finset (Sym2 V)} {b v t : V}
    {D F : Multiset (List V)} (hH : H ⊆ E) (he : s(b,v) ∈ E) (hbv : b ≠ v)
    (ht : t = b ∨ idle E t) (hd : stocked U H v D) (hchange : ends F + {v} = ends D + {b}) :
    stocked U E t F := by
  classical
  intro x hx
  have hcnt := congrArg (Multiset.count x) hchange
  simp only [Multiset.count_add, Multiset.count_singleton] at hcnt
  have hxD := hd x hx
  have idleH {y : V} (hi : idle E y) : idle H y := fun z hz => hi z (hH hz)
  by_cases hxv : x = v
  · subst x
    have hvD := hxD.2 (Or.inl rfl)
    have hn : ¬idle E v := fun hi => hi b (Sym2.eq_swap ▸ he)
    have hvt : v ≠ t := by
      rintro rfl
      exact ht.elim hbv.symm hn
    simp [hbv.symm] at hcnt
    exact ⟨by omega, fun h => (h.elim hvt hn).elim⟩
  by_cases hxb : x = b
  · subst x
    simp [hxv] at hcnt
    exact ⟨by omega, fun _ => by omega⟩
  simp only [if_neg hxv, if_neg hxb, add_zero] at hcnt
  rw [hcnt]
  refine ⟨hxD.1, fun h => hxD.2 (Or.inr (idleH ?_))⟩
  rcases h with rfl | hi
  · exact ht.resolve_left hxb
  · exact hi

private theorem build (U : Finset V) (E : Finset (Sym2 V)) (hp : proper E)
    (hU : ∀ e ∈ E, ∀ x ∈ e, x ∈ U) (t : V) :
    ∃ D : Multiset (List V), feet D = E.val ∧ (∀ p ∈ D, simple p) ∧
      D.card = U.card ∧ stocked U E t D := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | hne
  · let D := U.val.map (fun x => [x])
    have he : feet D = 0 := by simp [feet, D, Multiset.bind_map, foot, edges]
    have ht : ends D = U.val + U.val := by
      simp only [ends, D, Multiset.bind_map, tips, List.head?_cons, List.getLast?_singleton,
        Option.toList_some, Multiset.coe_singleton, Multiset.bind_add]
      have h := (Multiset.bind_singleton U.val (id : V → V)).trans (Multiset.map_id _)
      exact congrArg₂ (· + ·) h h
    refine ⟨D, he, ?_, by simp [D], ?_⟩
    · intro p hm
      obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hm
      simp [simple]
    · intro x hx
      rw [ht, Multiset.count_add, Multiset.count_eq_one_of_mem U.nodup hx]
      exact ⟨by decide, fun _ => by decide⟩
  · -- Aim at `t` if possible; otherwise `t` keeps its isolated-vertex reserve.
    obtain ⟨b, v, he, ht⟩ : ∃ b v, s(b,v) ∈ E ∧ (t = b ∨ idle E t) := by
      by_cases hi : idle E t
      · obtain ⟨b, v, he⟩ := Sym2.exists.mp hne
        exact ⟨b, v, he, Or.inr hi⟩
      · obtain ⟨v, he⟩ : ∃ v, s(t,v) ∈ E := by simpa [idle] using hi
        exact ⟨t, v, he, Or.inl rfl⟩
    let H := E.erase s(b,v)
    have hH : H ⊆ E := Finset.erase_subset ..
    have hprop : proper H := fun e hm => hp e (hH hm)
    have hbv : b ≠ v := fun h => hp _ he (Sym2.mk_isDiag_iff.mpr h)
    obtain ⟨D, heD, hsD, hcD, hstock⟩ := build U H hprop (fun e hm => hU e (hH hm)) v
    have hav {x : V} (hx : x ∈ U) : x ∈ ends D := Multiset.count_pos.mp (hstock x hx).1
    obtain ⟨F, hsF, hcF, heF, htF⟩ := absorb hprop heD hsD hbv (by simp [H])
      (hav (hU _ he _ (Sym2.mem_mk_right b v)))
      (fun y hy => hav (hU _ (hH hy) _ (Sym2.mem_mk_right b y)))
    refine ⟨F, ?_, hsF, hcF.trans hcD, stock_transfer hH he hbv ht hstock htF⟩
    rw [heF, heD, add_comm, Multiset.singleton_add]
    exact Multiset.cons_erase he
termination_by E.card
decreasing_by classical exact Finset.card_erase_lt_of_mem he

private theorem trim (D : Multiset (List V)) (hs : ∀ p ∈ D, simple p) :
    ∃ F : Multiset (List V), feet F = feet D ∧ (∀ p ∈ F, path p) ∧ F.card ≤ D.card := by
  let P (p : List V) := 2 ≤ p.length
  refine ⟨D.filter P, ?_, ?_, Multiset.card_le_card (Multiset.filter_le _ _)⟩
  · simp only [feet, Multiset.bind_filter]
    apply Multiset.bind_congr
    intro p hp
    split_ifs with h
    · rfl
    · have hpos := List.length_pos_iff.mpr (hs p hp).2
      have hl : p.length = 1 := by dsimp [P] at h; omega
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hl
      rfl
  · intro p hp
    obtain ⟨hm, hlen⟩ := Multiset.mem_filter.mp hp
    exact ⟨(hs p hm).1, hlen⟩

end PathPacking

/-- Every loopless finite edge set supported on `U` partitions into at most
`U.card` nontrivial simple paths. No finiteness assumption on `V` is needed. -/
theorem exists_path_partition {V : Type*} (E : Finset (Sym2 V)) (U : Finset V)
    (hE : proper E) (hU : ∀ e ∈ E, ∀ x ∈ e, x ∈ U) :
    ∃ D : Multiset (List V), parts E D ∧ (∀ p ∈ D, path p) ∧ D.card ≤ U.card := by
  rcases E.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, rfl, by simp, by simp⟩
  · obtain ⟨a, b, _⟩ := Sym2.exists.mp hne
    obtain ⟨D, he, hs, hc, _⟩ := PathPacking.build U E hE hU a
    obtain ⟨F, hf, hp, hl⟩ := PathPacking.trim D hs
    exact ⟨F, hf.trans he, hp, hl.trans_eq hc⟩

/-- Linear path-or-cycle decomposition, with absolute constant `K = 1`. -/
theorem exists_path_cycle_partition {V : Type*} (E : Finset (Sym2 V)) (U : Finset V)
    (hE : proper E) (hU : ∀ e ∈ E, ∀ x ∈ e, x ∈ U) :
    ∃ D : Multiset (List V), parts E D ∧ (∀ p ∈ D, path p ∨ cycle p) ∧ D.card ≤ U.card := by
  obtain ⟨D, hd, hp, hc⟩ := exists_path_partition E U hE hU
  exact ⟨D, hd, fun p h => Or.inl (hp p h), hc⟩

end EG184
