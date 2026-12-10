import FormalConjecturesUtil

/-!
# A Pósa rotation certificate

`rotation_certificate` works with a finite vertex set and unordered edges. Its
cycle is a duplicate-free word, with the closing edge tested by appending the
head. In the cycle alternative, even the whole closed neighborhood of `R` is
on the cycle.
-/

namespace EG184.Rotation

abbrev Edge := Sym2 ℕ
abbrev Word := List ℕ

/-- Adjacency in the unordered edge set. -/
abbrev Adj (E : Finset Edge) (a b : ℕ) : Prop := s(a,b) ∈ E

private theorem flip_adj {E : Finset Edge} {a b : ℕ} (h : Adj E a b) : Adj E b a := by
  change s(b,a) ∈ E
  rwa [Sym2.eq_swap (a := b) (b := a)]

/-- Edges between successive letters of the word (no implicit closing edge). -/
def edges (p : Word) : List Edge := p.zipWith (fun a b => s(a,b)) p.tail

theorem chain_iff_edges (E : Finset Edge) (p : Word) :
    p.IsChain (Adj E) ↔ ∀ e ∈ edges p, e ∈ E := by
  induction p using List.twoStepInduction with
  | nil => simp [edges]
  | singleton a => simp [edges]
  | cons_cons a b t _ ih =>
    change (a :: b :: t).IsChain (Adj E) ↔ ∀ e ∈ s(a,b) :: edges (b :: t), e ∈ E
    simp only [List.isChain_cons_cons, List.forall_mem_cons, ih, Adj]

/-- A word spelling a simple path, with all vertices in `A`. -/
structure Path (A : Finset ℕ) (E : Finset Edge) (p : Word) : Prop where
  nodup : p.Nodup
  vertices : p.toFinset ⊆ A
  chain : p.IsChain (Adj E)

/-- A simple cycle written without repeating its first vertex. -/
structure IsCycle (A : Finset ℕ) (E : Finset Edge) (t : Word) : Prop where
  nodup : t.Nodup
  length_ge : 3 ≤ t.length
  vertices : t.toFinset ⊆ A
  closed_edges : ∀ e ∈ edges (t ++ [t.headD 0]), e ∈ E

/-- The neighbors of one vertex. -/
def neighbors (A : Finset ℕ) (E : Finset Edge) (r : ℕ) : Finset ℕ :=
  A.filter fun x => Adj E r x

/-- All vertices adjacent to at least one member of `R` (possibly in `R`). -/
def neighborhood (A : Finset ℕ) (E : Finset Edge) (R : Finset ℕ) : Finset ℕ :=
  R.biUnion (neighbors A E)

/-- A path of maximum length among all simple path words in this graph. -/
structure Longest (A : Finset ℕ) (E : Finset Edge) (p : Word) : Prop extends Path A E p where
  maximal : ∀ q, Path A E q → q.length ≤ p.length

variable {A : Finset ℕ} {E : Finset Edge} {p q : Word}

private theorem Path.length_le {w : Word} (hw : Path A E w) : w.length ≤ A.card := by
  rw [← List.toFinset_card_of_nodup hw.nodup]
  exact Finset.card_le_card hw.vertices

private theorem longest_above {w : Word} (hw : Path A E w) :
    ∃ p, Longest A E p ∧ w.length ≤ p.length := by
  classical
  let D := fun k => ∃ q : Word, Path A E q ∧ q.length = k
  have hD : D w.length := ⟨w, hw, rfl⟩
  obtain ⟨p, hp, heq⟩ := Nat.findGreatest_spec (P := D) hw.length_le hD
  refine ⟨p, ⟨hp, ?_⟩, heq ▸ Nat.le_findGreatest hw.length_le hD⟩
  intro q hq
  rw [heq]
  exact Nat.le_findGreatest hq.length_le ⟨q, hq, rfl⟩

/-- The terminal vertex; used on nonempty words. -/
def tip (p : Word) : ℕ := p.getLastD 0

private theorem tip_mem {p : Word} (hp : p ≠ []) : tip p ∈ p := by
  cases p with
  | nil => contradiction
  | cons a t => simpa only [tip, List.getLastD_cons] using (List.getLastD_mem_cons (a := a) (l := t))

private theorem last_some_tip {p : Word} (hp : p ≠ []) : p.getLast? = some (tip p) := by
  cases p with
  | nil => contradiction
  | cons a t => simp [tip, List.getLast?_cons]

@[simp] private theorem tip_cut (l : Word) (b : ℕ) (s : Word) :
    tip (l ++ b :: s) = tip (b :: s) := by
  simp only [tip, List.getLastD_eq_getLast?, List.getLast?_append_cons]

@[simp] private theorem tip_two (b y : ℕ) (s : Word) : tip (b :: y :: s) = tip (y :: s) := by
  simp [tip]

@[simp] private theorem tip_turn (l : Word) (b y : ℕ) (s : Word) :
    tip (l ++ b :: (y :: s).reverse) = y := by
  rw [tip_cut]
  simp only [tip, List.getLastD_eq_getLast?,
    List.getLast?_cons_of_ne_nil (by simp : (y :: s).reverse ≠ []),
    List.getLast?_reverse, List.head?_cons, Option.getD_some]

/-- Finitely many suffix reversals from `p`. The pivot `b` stays fixed and
is joined to the old terminal. The next terminal is `y`. This also allows the
identity rotation when the old terminal immediately follows `b`. -/
inductive Reach (E : Finset Edge) (p : Word) : Word → Prop
  | base : Reach E p p
  | turn {l : Word} {b y : ℕ} {s : Word} (old : Reach E p (l ++ b :: y :: s))
      (chord : Adj E b (tip (l ++ b :: y :: s))) : Reach E p (l ++ b :: (y :: s).reverse)

theorem Reach.perm (h : Reach E p q) : q.Perm p := by
  induction h with
  | base => exact .refl _
  | @turn l b y s _ _ ih =>
    exact (List.Perm.append_left l ((List.reverse_perm (y :: s)).cons b)).trans ih

/-- Reversing the suffix preserves a symmetric chain relation, provided the
new chord also satisfies that relation. Used for graph edges and for a second
invariant in the counting argument. -/
private theorem turn_chain {D : ℕ → ℕ → Prop} (hsymm : ∀ a b, D a b → D b a)
    {l : Word} {b y : ℕ} {s : Word} (hc : (l ++ b :: y :: s).IsChain D)
    (chord : D b (tip (l ++ b :: y :: s))) : (l ++ b :: (y :: s).reverse).IsChain D := by
  obtain ⟨hleft, _, hright⟩ := List.isChain_append_cons_cons.mp hc
  refine List.isChain_split.mpr ⟨hleft, List.isChain_cons.mpr ⟨?_, ?_⟩⟩
  · rw [List.head?_reverse, last_some_tip (by simp)]
    simpa using chord
  · exact List.isChain_reverse.mpr (hright.imp hsymm)

theorem Reach.path (h : Reach E p q) (hp : Path A E p) : Path A E q := by
  refine ⟨h.perm.symm.nodup hp.nodup, ?_, ?_⟩
  · intro v hv
    exact hp.vertices (List.mem_toFinset.mpr (h.perm.subset (List.mem_toFinset.mp hv)))
  · induction h with
    | base => exact hp.chain
    | turn _ chord ih => exact turn_chain (fun _ _ => flip_adj) ih chord

/-- Set of terminal vertices obtainable from `p`. -/
noncomputable def terminals (E : Finset Edge) (p : Word) : Finset ℕ := by
  classical exact p.toFinset.filter fun r => ∃ q, Reach E p q ∧ tip q = r

private theorem mem_terminals {r : ℕ} :
    r ∈ terminals E p ↔ r ∈ p ∧ ∃ q, Reach E p q ∧ tip q = r := by
  classical simp [terminals]

private theorem Reach.ne_nil (h : Reach E p q) (hp : p ≠ []) : q ≠ [] := by
  rintro rfl
  exact hp (List.length_eq_zero_iff.mp h.perm.length_eq.symm)

theorem Reach.tip_mem_terminals (h : Reach E p q) (hp : p ≠ []) : tip q ∈ terminals E p :=
  mem_terminals.mpr ⟨h.perm.subset (tip_mem (h.ne_nil hp)), q, h, rfl⟩

private theorem chain_snoc {D : ℕ → ℕ → Prop} {q : Word} {x : ℕ} (hc : q.IsChain D)
    (he : D (tip q) x) : (q ++ [x]).IsChain D := by
  apply hc.append (.singleton _)
  intro a ha b hb
  change q.getLast? = some a at ha
  have := show tip q = a by simp [tip, ha]
  obtain rfl : x = b := by simpa using hb
  rwa [← this]

/-- A neighbor of a reachable terminal is on the corresponding path; otherwise
that word could be extended past maximum length. -/
private theorem neighbor_on_path (hp : Longest A E p) (hq : Reach E p q) {x : ℕ}
    (hx : x ∈ neighbors A E (tip q)) : x ∈ q := by
  obtain ⟨hxA, he⟩ := Finset.mem_filter.mp hx
  by_contra hnot
  have hpath := hq.path hp.toPath
  have hext : Path A E (q ++ [x]) := by
    refine ⟨List.nodup_append.mpr ⟨hpath.nodup, by simp, ?_⟩, ?_, chain_snoc hpath.chain he⟩
    · intro a ha b hb hab
      obtain rfl : b = x := List.mem_singleton.mp hb
      exact hnot (hab ▸ ha)
    · simpa using Finset.union_subset hpath.vertices (Finset.singleton_subset_iff.mpr hxA)
  have := hp.maximal _ hext
  simp [hq.perm.length_eq] at this

private theorem neighborhood_on_path (hp : Longest A E p) :
    neighborhood A E (terminals E p) ⊆ p.toFinset := by
  intro x hx
  obtain ⟨r, hr, hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨q, hq, rfl⟩ := (mem_terminals.mp hr).2
  exact List.mem_toFinset.mpr (hq.perm.subset (neighbor_on_path hp hq hx))

/- The closed-neighborhood bound. -/

/-- Total successor function; the default value at the end is immaterial. -/
private def after (p : Word) (x : ℕ) : ℕ := p[p.idxOf x + 1]?.getD x

private theorem after_pair {l s : Word} {a b : ℕ} (hn : (l ++ a :: b :: s).Nodup) :
    after (l ++ a :: b :: s) a = b := by
  have ha : a ∉ l := List.disjoint_right.mp hn.disjoint (by simp)
  simp [after, List.idxOf_append_of_notMem ha]

private theorem before_pair {l s : Word} {a b : ℕ} (hn : (l ++ a :: b :: s).Nodup) :
    after (l ++ a :: b :: s).reverse b = a := by
  have heq : (l ++ a :: b :: s).reverse = s.reverse ++ b :: a :: l.reverse := by
    simp [List.reverse_append, List.reverse_cons, List.append_assoc]
  rw [heq]
  exact after_pair (heq ▸ List.nodup_reverse.mpr hn)

/-- Endpoints and their immediate successors/predecessors on the *original* word. -/
private def cover (p : Word) (R : Finset ℕ) : Finset ℕ :=
  R ∪ (R.image (after p) ∪ R.image (after p.reverse))

/-- An edge meeting `R` has its opposite vertex in `C`. -/
private def Bounded (R C : Finset ℕ) (a b : ℕ) : Prop :=
  (a ∈ R → b ∈ C) ∧ (b ∈ R → a ∈ C)

private theorem bounded_base (hn : p.Nodup) (R : Finset ℕ) :
    p.IsChain (Bounded R (cover p R)) := by
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  rintro a b l s rfl
  constructor
  · intro ha
    exact Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨a, ha, after_pair hn⟩))
  · intro hb
    exact Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨b, hb, before_pair hn⟩))

private theorem turn_end (hp0 : p ≠ []) {l s : Word} {b y : ℕ}
    (hq : Reach E p (l ++ b :: y :: s)) (chord : Adj E b (tip (l ++ b :: y :: s))) :
    y ∈ terminals E p := by
  simpa only [tip_turn] using (hq.turn chord).tip_mem_terminals hp0

/-- The pivot already belongs to the cover: before the rotation it is next to
`y`, which is the *new* terminal. Thus the added chord (from the pivot to the
old terminal) preserves `Bounded`; all other retained edges just keep or
reverse their orientation. -/
private theorem bounded_reach (hp0 : p ≠ []) (hn : p.Nodup) (hq : Reach E p q) :
    q.IsChain (Bounded (terminals E p) (cover p (terminals E p))) := by
  induction hq with
  | base => exact bounded_base hn _
  | @turn l b y s old chord ih =>
    have hy := turn_end hp0 old chord
    have hb := (List.isChain_append_cons_cons.mp ih).2.1.2 hy
    apply turn_chain (fun _ _ h => ⟨h.2, h.1⟩) ih
    exact ⟨fun _ => Finset.mem_union_left _ (old.tip_mem_terminals hp0), fun _ => hb⟩

private theorem neighborhood_subset_cover (hp : Longest A E p) (hp0 : p ≠ []) :
    neighborhood A E (terminals E p) ⊆ cover p (terminals E p) := by
  intro x hx
  obtain ⟨r, hr, hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨q, hq, rfl⟩ := (mem_terminals.mp hr).2
  obtain ⟨l, s, rfl⟩ := List.append_of_mem (neighbor_on_path hp hq hx)
  cases s with
  | nil =>
    apply Finset.mem_union_left
    simpa [tip] using hr
  | cons y s =>
    have hy := turn_end hp0 hq (flip_adj (Finset.mem_filter.mp hx).2)
    exact (List.isChain_append_cons_cons.mp (bounded_reach hp0 hp.nodup hq)).2.1.2 hy

/-- The terminal vertices of rotations of a longest path have small closed neighborhood. -/
theorem terminals_bound (hp : Longest A E p) (hp0 : p ≠ []) :
    (terminals E p ∪ neighborhood A E (terminals E p)).card ≤ 3 * (terminals E p).card := by
  let R := terminals E p
  have hsub : R ∪ neighborhood A E R ⊆ cover p R :=
    Finset.union_subset (Finset.subset_union_left) (neighborhood_subset_cover hp hp0)
  have h1 := Finset.card_union_le R (R.image (after p) ∪ R.image (after p.reverse))
  have h2 := Finset.card_union_le (R.image (after p)) (R.image (after p.reverse))
  have h3 : (R.image (after p)).card ≤ R.card := Finset.card_image_le
  have h4 : (R.image (after p.reverse)).card ≤ R.card := Finset.card_image_le
  apply (Finset.card_le_card hsub).trans
  change (R ∪ (R.image (after p) ∪ R.image (after p.reverse))).card ≤ 3 * R.card
  omega

/- A cycle around the terminal set. -/

/-- Split the word at its first vertex in `N`. -/
private theorem first_hit {N : Finset ℕ} {p : Word} (hex : ∃ x ∈ p, x ∈ N) :
    ∃ L x s, p = L ++ x :: s ∧ x ∈ N ∧ ∀ a ∈ L, a ∉ N := by
  induction p with
  | nil => simp at hex
  | cons a t ih =>
    by_cases ha : a ∈ N
    · exact ⟨[], a, t, rfl, ha, by simp⟩
    · obtain ⟨v, hv, hvN⟩ := hex
      have hvt : v ∈ t := (List.mem_cons.mp hv).resolve_left (fun heq => ha (heq ▸ hvN))
      obtain ⟨L, x, s, ht, hx, hL⟩ := ih ⟨v, hvt, hvN⟩
      exact ⟨a :: L, x, s, by simp [ht], hx, List.forall_mem_cons.mpr ⟨ha, hL⟩⟩

/-- Replacing the part after a pivot outside `L` cannot disturb a prefix
`L ++ [x]`. (The pivot may be `x`.) -/
private theorem replace_after {L u w s : Word} {x b : ℕ}
    (heq : u ++ b :: w = L ++ x :: s) (hb : b ∉ L) (v : Word) :
    ∃ t, u ++ b :: v = L ++ x :: t := by
  induction L generalizing u s with
  | nil =>
    cases u with
    | nil =>
      have h : b = x := (List.cons.inj heq).1
      exact ⟨v, by simp [h]⟩
    | cons a u =>
      have h : a = x := (List.cons.inj heq).1
      exact ⟨u ++ b :: v, by simp [h]⟩
  | cons a L ih =>
    cases u with
    | nil => exact (hb (List.mem_cons.mpr (Or.inl (List.cons.inj heq).1))).elim
    | cons c u =>
      obtain ⟨hca, ht⟩ := List.cons.inj heq
      obtain ⟨t, he⟩ := ih ht (fun h => hb (List.mem_cons_of_mem a h))
      exact ⟨t, by simp [hca, he]⟩

private theorem fixed_prefix (hp : Path A E p) (hp0 : p ≠ []) {L s : Word} {x : ℕ}
    (heq : p = L ++ x :: s) (hL : ∀ a ∈ L, a ∉ neighborhood A E (terminals E p))
    (hq : Reach E p q) : ∃ t, q = L ++ x :: t := by
  induction hq with
  | base => exact ⟨s, heq⟩
  | @turn l b y z old chord ih =>
    have hbA : b ∈ A := (old.path hp).vertices (by simp)
    have hbN : b ∈ neighborhood A E (terminals E p) :=
      Finset.mem_biUnion.mpr ⟨_, old.tip_mem_terminals hp0,
        Finset.mem_filter.mpr ⟨hbA, flip_adj chord⟩⟩
    obtain ⟨t, ht⟩ := ih
    exact replace_after ht (fun hb => hL b hb hbN) _

private theorem tip_has_neighbor (hp : Path A E p) (hlen : 2 ≤ p.length) :
    (neighbors A E (tip p)).Nonempty := by
  induction p using List.reverseRecOn with
  | nil => simp at hlen
  | append_singleton l a _ =>
    have hl : l ≠ [] := by rintro rfl; simp at hlen
    have he := hp.chain.rel_getLast_head_of_append hl (by simp)
    refine ⟨l.getLast hl, Finset.mem_filter.mpr ⟨hp.vertices ?_, ?_⟩⟩
    · simp [List.getLast_mem]
    · simpa [tip] using flip_adj he

/-- If there is no degree-one vertex, the earliest neighbor of a reachable
terminal starts a suffix that can be closed. Its prefix stays fixed under all
rotations, so this suffix contains every reachable terminal and every one of
their neighbors. -/
theorem cycle_of_longest (hp : Longest A E p) (hlen : 2 ≤ p.length)
    (loopless : ∀ v, ¬ Adj E v v) (hdeg : ∀ v ∈ A, (neighbors A E v).card ≠ 1) :
    ∃ t, IsCycle A E t ∧ terminals E p ∪ neighborhood A E (terminals E p) ⊆ t.toFinset := by
  let R := terminals E p
  let N := neighborhood A E R
  have hp0 : p ≠ [] := by rintro rfl; simp at hlen
  have htip : tip p ∈ R := (Reach.base (E := E) (p := p)).tip_mem_terminals hp0
  obtain ⟨v, hv⟩ := tip_has_neighbor hp.toPath hlen
  have hvN : v ∈ N := Finset.mem_biUnion.mpr ⟨tip p, htip, hv⟩
  obtain ⟨L, x, t₀, heq, hxN, hL⟩ := first_hit ⟨v, List.mem_toFinset.mp (neighborhood_on_path hp hvN), hvN⟩
  have pref {w : Word} (hw : Reach E p w) : ∃ t, w = L ++ x :: t :=
    fixed_prefix hp.toPath hp0 heq hL hw
  have avoidR {r : ℕ} (hr : r ∈ R) : r ∉ L := by
    obtain ⟨w, hw, rfl⟩ := (mem_terminals.mp hr).2
    obtain ⟨t, rfl⟩ := pref hw
    rw [tip_cut]
    exact List.disjoint_right.mp (hw.path hp.toPath).nodup.disjoint (tip_mem (by simp))
  obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.mp hxN
  obtain ⟨q, hq, hqr⟩ := (mem_terminals.mp hr).2
  obtain ⟨s, rfl⟩ := pref hq
  have hpath := hq.path hp.toPath
  have hnd : (x :: s).Nodup := hpath.nodup.of_append_right
  have hA : (x :: s).toFinset ⊆ A := by
    intro u hu
    exact hpath.vertices (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp hu)))
  have hwhole : R ∪ N ⊆ p.toFinset := Finset.union_subset
    (fun _ h => List.mem_toFinset.mpr (mem_terminals.mp h).1) (neighborhood_on_path hp)
  have hsub : R ∪ N ⊆ (x :: s).toFinset := by
    intro u hu
    have hm := hq.perm.symm.subset (List.mem_toFinset.mp (hwhole hu))
    apply List.mem_toFinset.mpr
    apply (List.mem_append.mp hm).resolve_left
    rcases Finset.mem_union.mp hu with hu | hu
    · exact avoidR hu
    · exact fun huL => hL _ huL hu
  -- A terminal on the closing chord has at least two distinct neighbors.
  -- It and those neighbors are in the suffix, so this is not a two-vertex cycle.
  have hrA : r ∈ A := hp.vertices (List.mem_toFinset.mpr (mem_terminals.mp hr).1)
  have hpos := Finset.card_pos.mpr (show (neighbors A E r).Nonempty from ⟨x, hxr⟩)
  have htwo : 2 ≤ (neighbors A E r).card := by
    have := hdeg r hrA
    omega
  have hnr : r ∉ neighbors A E r := fun h => loopless r (Finset.mem_filter.mp h).2
  have hstar : insert r (neighbors A E r) ⊆ R ∪ N := Finset.insert_subset
    (Finset.mem_union_left _ hr) (fun z hz => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, hz⟩))
  have hcard := Finset.card_le_card (hstar.trans hsub)
  rw [Finset.card_insert_of_notMem hnr, List.toFinset_card_of_nodup hnd] at hcard
  refine ⟨x :: s, ⟨hnd, by omega, hA, ?_⟩, hsub⟩
  have hend : tip (x :: s) = r := by simpa only [tip_cut] using hqr
  have hclose : Adj E (tip (x :: s)) x := hend ▸ (Finset.mem_filter.mp hxr).2
  exact (chain_iff_edges _ _).mp (chain_snoc hpath.chain.right_of_append hclose)

/-- **Pósa rotation certificate.** A finite loopless graph with an edge has a
vertex of degree one, or a simple cycle containing a nonempty set `R` and all
its neighbors, with `|R ∪ N(R)| ≤ 3 |R|`. Isolated vertices are allowed. -/
theorem rotation_certificate (A : Finset ℕ) (E : Finset Edge)
    (supported : ∀ {a b : ℕ}, Adj E a b → a ∈ A ∧ b ∈ A)
    (loopless : ∀ v, ¬ Adj E v v) (hedge : E.Nonempty) :
    (∃ v ∈ A, (neighbors A E v).card = 1) ∨
    ∃ (t : Word) (R : Finset ℕ), IsCycle A E t ∧ R.Nonempty ∧
      R ∪ neighborhood A E R ⊆ t.toFinset ∧ (R ∪ neighborhood A E R).card ≤ 3 * R.card := by
  by_cases hd : ∃ v ∈ A, (neighbors A E v).card = 1
  · exact Or.inl hd
  right
  obtain ⟨a, b, hab⟩ := Sym2.exists.mp hedge
  obtain ⟨ha, hb⟩ := supported hab
  have hne : a ≠ b := by rintro rfl; exact loopless _ hab
  have hw : Path A E [a,b] := by
    refine ⟨by simp [hne], ?_, List.isChain_pair.mpr hab⟩
    simpa using Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  obtain ⟨p, hp, hlen⟩ := longest_above hw
  have hp0 : p ≠ [] := by rintro rfl; simp at hlen
  obtain ⟨t, ht, hsub⟩ := cycle_of_longest hp hlen loopless (fun v hv h => hd ⟨v, hv, h⟩)
  exact ⟨t, terminals E p, ht, ⟨tip p, Reach.base.tip_mem_terminals hp0⟩,
    hsub, terminals_bound hp hp0⟩

end EG184.Rotation
