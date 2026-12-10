import Submission.Basic184

/-! # Pósa rotations and a cycle through the reachable endpoints

Internally, paths are written **from the movable endpoint**. Thus a rotation
reverses a nonempty prefix and fixes the pivot and everything after it.
-/

open EG184
open scoped Classical

namespace EG184.Posa

variable {V : Type*} {E : Finset (Sym2 V)}

private def Link (E : Finset (Sym2 V)) (x y : V) : Prop := s(x, y) ∈ E

private theorem link_symm {x y : V} (h : Link E x y) : Link E y x := by
  change s(y,x) ∈ E
  rw [Sym2.eq_swap]
  exact h

private theorem link_ne (hE : proper E) {x y : V} (h : Link E x y) : x ≠ y :=
  fun he => hE _ h (Sym2.mk_isDiag_iff.mpr he)

private theorem mem_adj (hE : proper E) {x y : V} : y ∈ adj E x ↔ Link E x y := by
  simp only [adj, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase, Sym2.mem_toFinset]
  constructor
  · rintro ⟨e, ⟨he, hx⟩, hne, hy⟩
    change s(x,y) ∈ E
    rwa [← (Sym2.mem_and_mem_iff hne.symm |>.mp ⟨hx, hy⟩)]
  · intro h
    exact ⟨_, ⟨h, Sym2.mem_mk_left _ _⟩, (link_ne hE h).symm, Sym2.mem_mk_right _ _⟩

private structure Longest (E : Finset (Sym2 V)) (P : List V) : Prop where
  nodup : P.Nodup
  chain : P.IsChain (Link E)
  two_le : 2 ≤ P.length
  max_length : ∀ q : List V, q.Nodup → q.IsChain (Link E) → q.length ≤ P.length

private theorem exists_longest [Fintype V] (hE : proper E) (hne : E.Nonempty) :
    ∃ P, Longest E P := by
  obtain ⟨a, b, hab⟩ := Sym2.exists.mp hne
  let A (n : ℕ) := ∃ q : List V, q.Nodup ∧ q.IsChain (Link E) ∧ q.length = n
  have h₂ : A 2 := ⟨[a,b], by simp [link_ne hE hab],
    .cons_cons hab (.singleton _), rfl⟩
  have hb : 2 ≤ Fintype.card V := by
    obtain ⟨q, hq, _, hl⟩ := h₂
    exact hl ▸ hq.length_le_card
  obtain ⟨P, hd, hc, hl⟩ := Nat.findGreatest_spec hb h₂
  refine ⟨P, hd, hc, hl ▸ Nat.le_findGreatest hb h₂, ?_⟩
  intro q hq hcq
  rw [hl]
  exact Nat.le_findGreatest hq.length_le_card (show A q.length from ⟨q, hq, hcq, rfl⟩)

/-- Reverse `r :: l`, using the chord from `r` to `w`. The pivot `w` is
not reversed. A one-vertex prefix is allowed (the rotation does nothing). -/
private inductive Reach (E : Finset (Sym2 V)) (P : List V) : List V → Prop
  | start : Reach E P P
  | turn {r w : V} {l s : List V} (old : Reach E P ((r :: l) ++ w :: s))
      (chord : Link E r w) : Reach E P ((r :: l).reverse ++ w :: s)

private theorem rotate_chain {A : V → V → Prop} (hs : ∀ {a b}, A a b → A b a)
    {r w : V} {l s : List V} (h : ((r :: l) ++ w :: s).IsChain A) (ha : A r w) :
    ((r :: l).reverse ++ w :: s).IsChain A := by
  have hc : (r :: l).IsChain A := h.left_of_append
  have hc' : (r :: l).reverse.IsChain A :=
    List.isChain_reverse.mpr (hc.imp fun {_ _} hxy => hs hxy)
  apply hc'.append h.right_of_append
  simpa only [List.getLast?_reverse, List.head?_cons, Option.mem_some_iff, forall_eq'] using ha

private theorem Reach.perm {P q : List V} (h : Reach E P q) : q.Perm P := by
  induction h with
  | start => exact .refl _
  | turn old chord ih => exact ((List.reverse_perm _).append_right _).trans ih

private theorem Reach.chain {P q : List V} (h : Reach E P q) (hc : P.IsChain (Link E)) :
    q.IsChain (Link E) := by
  induction h with
  | start => exact hc
  | turn old chord ih => exact rotate_chain (fun hxy => link_symm hxy) ih chord

variable [Fintype V]

private noncomputable def ends (E : Finset (Sym2 V)) (P : List V) : Finset V :=
  Finset.univ.filter (fun r => ∃ t, Reach E P (r :: t))

private theorem mem_ends {P : List V} {r : V} : r ∈ ends E P ↔ ∃ t, Reach E P (r :: t) := by
  simp [ends]

private theorem turn_end {P : List V} {r w : V} {l s : List V}
    (h : Reach E P ((r :: l) ++ w :: s)) (ha : Link E r w) :
    (r :: l).getLast (by simp) ∈ ends E P := by
  have hh : ((r :: l).reverse ++ w :: s).head? = some ((r :: l).getLast (by simp)) := by
    rw [List.head?_append_of_ne_nil _ (by simp), List.head?_reverse,
      List.getLast?_eq_some_getLast]
  obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp hh
  exact mem_ends.mpr ⟨t, ht ▸ h.turn ha⟩

omit [Fintype V] in
private theorem neighbor_on_word {P t : List V} (hp : Longest E P) {r w : V}
    (hr : Reach E P (r :: t)) (ha : Link E r w) : w ∈ r :: t := by
  by_contra hn
  have hd := hr.perm.nodup_iff.mpr hp.nodup
  have hl := hp.max_length (w :: r :: t) (List.nodup_cons.mpr ⟨hn, hd⟩)
    (.cons_cons (link_symm ha) (hr.chain hp.chain))
  have he := hr.perm.length_eq
  simp only [List.length_cons] at hl he
  omega

private theorem ends_nonempty {P : List V} (hp : Longest E P) : (ends E P).Nonempty := by
  cases P with
  | nil => have := hp.two_le; simp at this
  | cons a l => exact ⟨a, mem_ends.mpr ⟨l, .start⟩⟩

private theorem ends_active (hE : proper E) {P : List V} (hp : Longest E P)
    {r : V} (hr : r ∈ ends E P) : (adj E r).Nonempty := by
  obtain ⟨t, ht⟩ := mem_ends.mp hr
  cases t with
  | nil => have := ht.perm.length_eq ▸ hp.two_le; simp_all
  | cons y ys => exact ⟨y, (mem_adj hE).mpr (ht.chain hp.chain).rel⟩

private theorem neighbors_on_original (hE : proper E) {P : List V} (hp : Longest E P)
    {w : V} (hw : w ∈ (ends E P).biUnion (adj E)) : w ∈ P := by
  obtain ⟨r, hr, ha⟩ := Finset.mem_biUnion.mp hw
  obtain ⟨t, ht⟩ := mem_ends.mp hr
  exact ht.perm.mem_iff.mp (neighbor_on_word hp ht ((mem_adj hE).mp ha))

/-- The endpoints and their two immediate path neighbors on the original word.
At a missing neighbor, the index formula just returns the endpoint itself. -/
private noncomputable def window (P : List V) (R : Finset V) : Finset V :=
  R ∪ R.image (fun a => P.getD (P.idxOf a + 1) a) ∪ R.image (fun a => P.getD (P.idxOf a - 1) a)

omit [Fintype V] in
private theorem in_window {P : List V} {R : Finset V} {r : V} (hr : r ∈ R) : r ∈ window P R :=
  Finset.mem_union_left _ (Finset.mem_union_left _ hr)

omit [Fintype V] in
private theorem card_window (P : List V) (R : Finset V) : (window P R).card ≤ 3 * R.card := by
  let f := fun a => P.getD (P.idxOf a + 1) a
  let g := fun a => P.getD (P.idxOf a - 1) a
  change (R ∪ R.image f ∪ R.image g).card ≤ _
  have h₁ := Finset.card_union_le R (R.image f)
  have h₂ := Finset.card_union_le (R ∪ R.image f) (R.image g)
  have h₃ : (R.image f).card ≤ R.card := Finset.card_image_le
  have h₄ : (R.image g).card ≤ R.card := Finset.card_image_le
  omega

/-- A symmetric condition on consecutive vertices: path neighbors of `R`
are covered by `C`. -/
private def Covered (R C : Finset V) (a b : V) : Prop := (a ∈ R → b ∈ C) ∧ (b ∈ R → a ∈ C)

omit [Fintype V] in
private theorem original_covered {P : List V} (hd : P.Nodup) (R : Finset V) :
    P.IsChain (Covered R (window P R)) := by
  apply List.isChain_iff_getElem.mpr
  intro i hi
  constructor
  · intro hr
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨P[i], hr, ?_⟩
    simp only [hd.idxOf_getElem, List.getD_eq_getElem P _ hi]
  · intro hr
    apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨P[i+1], hr, ?_⟩
    simp only [hd.idxOf_getElem, Nat.add_sub_cancel, List.getD_eq_getElem P _ (by omega : i < P.length)]

/-- The only new consecutive pair is `(r,w)`. Its pivot `w` was next to
the *new* reachable endpoint before the turn, so it was already covered. -/
private theorem reachable_covered {P q : List V} (hd : P.Nodup) (h : Reach E P q) :
    q.IsChain (Covered (ends E P) (window P (ends E P))) := by
  induction h with
  | start => exact original_covered hd _
  | @turn r w l s old chord ih =>
    have hr : r ∈ ends E P := mem_ends.mpr ⟨_, old⟩
    have hb := ih.rel_getLast_head_of_append (List.cons_ne_nil r l) (List.cons_ne_nil w s)
    apply rotate_chain (fun hxy => ⟨hxy.2, hxy.1⟩) ih
    exact ⟨fun _ => hb.1 (turn_end old chord), fun _ => in_window hr⟩

private theorem neighbor_in_window (hE : proper E) {P : List V} (hp : Longest E P)
    {w : V} (hw : w ∈ (ends E P).biUnion (adj E)) : w ∈ window P (ends E P) := by
  obtain ⟨r, hr, ha⟩ := Finset.mem_biUnion.mp hw
  obtain ⟨t, ht⟩ := mem_ends.mp hr
  have chord := (mem_adj hE).mp ha
  have hw' := neighbor_on_word hp ht chord
  obtain ⟨l, s, rfl, _⟩ := List.eq_append_cons_of_mem
    ((List.mem_cons.mp hw').resolve_left (link_ne hE chord).symm)
  have old : Reach E P ((r :: l) ++ w :: s) := ht
  exact ((reachable_covered hp.nodup old).rel_getLast_head_of_append
    (List.cons_ne_nil r l) (List.cons_ne_nil w s)).1 (turn_end old chord)

private theorem closed_neighbors_bound (hE : proper E) {P : List V} (hp : Longest E P) :
    (ends E P ∪ (ends E P).biUnion (adj E)).card ≤ 3 * (ends E P).card := by
  apply le_trans (Finset.card_le_card (t := window P (ends E P)) ?_) (card_window _ _)
  intro w hw
  exact (Finset.mem_union.mp hw).elim in_window (neighbor_in_window hE hp)

omit [Fintype V] in
/-- Split a word at its last vertex satisfying `A`. In the usual orientation
of the path (from the fixed endpoint), this is the *first* such vertex. -/
private theorem split_last {A : V → Prop} {P : List V} (hex : ∃ v ∈ P, A v) :
    ∃ (pre : List V) (x : V) (t : List V),
      P = pre ++ x :: t ∧ A x ∧ ∀ y ∈ t, ¬ A y := by
  induction P with
  | nil => simp at hex
  | cons a l ih =>
    by_cases hl : ∃ v ∈ l, A v
    · obtain ⟨pre, x, t, he, hx, ht⟩ := ih hl
      exact ⟨a :: pre, x, t, by rw [he, List.cons_append], hx, ht⟩
    · have ha : A a := by
        obtain ⟨v, hv, hAv⟩ := hex
        rcases List.mem_cons.mp hv with rfl | hmem
        · exact hAv
        · exact (hl ⟨v, hmem, hAv⟩).elim
      exact ⟨[], a, l, rfl, ha, fun y hy hAy => hl ⟨y, hy, hAy⟩⟩

/-- No pivot belongs to `t`. Since the two suffixes beginning at `x` and
at the pivot are comparable, the whole suffix `x :: t` survives each turn. -/
private theorem fixed_suffix (hE : proper E) {P q t : List V} {x : V}
    (hs : x :: t <:+ P) (ht : ∀ y ∈ t, y ∉ (ends E P).biUnion (adj E)) (hq : Reach E P q) :
    x :: t <:+ q := by
  induction hq with
  | start => exact hs
  | @turn r w l s old chord ih =>
    have hw : w ∈ (ends E P).biUnion (adj E) :=
      Finset.mem_biUnion.mpr ⟨r, mem_ends.mpr ⟨_, old⟩, (mem_adj hE).mpr chord⟩
    apply List.suffix_append_of_suffix
    rcases List.suffix_or_suffix_of_suffix ih (List.suffix_append (r :: l) (w :: s)) with h | h
    · exact h
    · rcases List.suffix_cons_iff.mp h with he | hsub
      · simp [he]
      · exact (ht w (hsub.subset (by simp)) hw).elim

omit [Fintype V] in
private theorem chain_edges {q : List V} (h : q.IsChain (Link E)) : (edges q).toFinset ⊆ E := by
  induction q with
  | nil => simp [edges]
  | cons a l ih =>
    cases l with
    | nil => simp [edges]
    | cons b t =>
      rw [edges, List.toFinset_cons, Finset.insert_subset_iff]
      exact ⟨h.rel, ih h.tail⟩

private theorem end_cycle (hE : proper E) {P : List V} (hp : Longest E P)
    (hdeg : ∀ v, (adj E v).Nonempty → 2 ≤ (adj E v).card) :
    ∃ p : List V, cycle p ∧ (edges p).toFinset ⊆ E ∧ ends E P ⊆ p.toFinset := by
  -- Split at the last vertex `x` neighboring some reachable endpoint.
  obtain ⟨v, hv⟩ := (ends_nonempty hp).biUnion (fun _ hr => ends_active hE hp hr)
  obtain ⟨pre, x, tail, hP, hx, htail⟩ := split_last
    (A := fun y => y ∈ (ends E P).biUnion (adj E)) ⟨v, neighbors_on_original hE hp hv, hv⟩
  have fixed {q : List V} (hq : Reach E P q) : x :: tail <:+ q :=
    fixed_suffix hE ⟨pre, hP.symm⟩ htail hq
  -- In a word starting at `a`, the fixed `tail` lies strictly after `a`.
  have outside {a : V} (ha : a ∈ ends E P) : a ∉ tail := by
    obtain ⟨u, hu⟩ := mem_ends.mp ha
    have hs := fixed hu
    have hsub : tail <:+ u := List.suffix_of_suffix_length_le
      ((List.suffix_cons x tail).trans hs) (List.suffix_cons a u)
      (Nat.le_of_succ_le_succ hs.length_le)
    exact fun hat => (List.nodup_cons.mp (hu.perm.nodup_iff.mpr hp.nodup)).1 (hsub.subset hat)
  -- Choose a word whose head `r` can close to `x`.
  obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.mp hx
  have chord := (mem_adj hE).mp hxr
  obtain ⟨l, hq⟩ := mem_ends.mp hr
  obtain ⟨front, hfront⟩ := fixed hq
  obtain ⟨m, rfl⟩ : ∃ m : List V, l = m ++ x :: tail := by
    rcases List.cons_eq_append_iff.mp hfront.symm with ⟨_, h⟩ | ⟨m, _, he⟩
    · exact (link_ne hE chord (List.cons.inj h.symm).1).elim
    · exact ⟨m, he⟩
  -- If `r,x` were consecutive here, every neighbor of `r` would be `x`:
  -- no neighbor can be off the word, equal to `r`, or in `tail`.
  have hm : m ≠ [] := by
    rintro rfl
    obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (hdeg r (ends_active hE hp hr)) x
    have hyN : y ∈ (ends E P).biUnion (adj E) := Finset.mem_biUnion.mpr ⟨r, hr, hy⟩
    have hlink := (mem_adj hE).mp hy
    have hmem := neighbor_on_word hp hq hlink
    simp only [List.nil_append, List.mem_cons] at hmem
    rcases hmem with he | he | ht
    · exact link_ne hE hlink he.symm
    · exact hyx he
    · exact htail y ht hyN
  let core := (r :: m) ++ [x]
  have heq : core ++ tail = r :: (m ++ x :: tail) := by simp [core, List.append_assoc]
  have full : Reach E P (core ++ tail) := heq.symm ▸ hq
  have hd := (List.nodup_append.mp (full.perm.nodup_iff.mpr hp.nodup)).1
  have hc : (core ++ [r]).IsChain (Link E) := by
    change (((r :: m) ++ [x]) ++ [r]).IsChain (Link E)
    rw [List.append_assoc]
    exact List.isChain_append_cons_cons.mpr
      ⟨(full.chain hp.chain).left_of_append, link_symm chord, .singleton r⟩
  refine ⟨core ++ [r], ⟨r, m ++ [x], rfl, hd, ?_⟩, chain_edges hc, ?_⟩
  · have := List.length_pos_iff.mpr hm
    simp only [List.length_append, List.length_singleton]
    omega
  · intro a ha
    obtain ⟨u, hu⟩ := mem_ends.mp ha
    have haP : a ∈ P := hu.perm.mem_iff.mp (by simp)
    have haCore := (List.mem_append.mp (full.perm.mem_iff.mpr haP)).resolve_right (outside ha)
    exact List.mem_toFinset.mpr (List.mem_append_left _ haCore)

end EG184.Posa

namespace EG184

/-- Pósa's endpoint rotation lemma with a cycle through the endpoint set.
Only vertices incident to an edge need satisfy the minimum-degree hypothesis;
isolated vertices are allowed. The set `S` consists of the movable endpoints
reachable by rotations of a longest path with its other endpoint fixed. -/
theorem posa_endpoint_rotation {V : Type*} [Fintype V] (E : Finset (Sym2 V))
    (hE : proper E) (hne : E.Nonempty) (hdeg : ∀ v, (adj E v).Nonempty → 2 ≤ (adj E v).card) :
    ∃ S : Finset V, S.Nonempty ∧ (∀ v ∈ S, (adj E v).Nonempty) ∧
      (S ∪ S.biUnion (adj E)).card ≤ 3 * S.card ∧
      ∃ p : List V, cycle p ∧ (edges p).toFinset ⊆ E ∧ S ⊆ p.toFinset := by
  obtain ⟨P, hp⟩ := Posa.exists_longest hE hne
  exact ⟨Posa.ends E P, Posa.ends_nonempty hp, fun _ h => Posa.ends_active hE hp h,
    Posa.closed_neighbors_bound hE hp, Posa.end_cycle hE hp hdeg⟩

end EG184
