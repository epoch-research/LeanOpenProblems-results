import Submission.Core

/-!
# Longest path rotations

The active end is the first vertex of a list. We allow the trivial rotation at
its immediate neighbor; thus even a longest path consisting of one edge admits
a pivot. Among all reachable pivots, choose one reversing a prefix of maximum
length `m`. No rotation changes the set of the first `m` vertices. Consequently
all reachable active ends lie on the cycle exhibited by a maximum pivot, or
else form a singleton when `m = 1`.
-/

namespace EGSolve

open SimpleGraph Finset

namespace Rotation

variable {V : Type*} {G : SimpleGraph V} {P L : List V}

/-- Reverse the prefix strictly before a pivot, keeping the pivot and suffix in place. -/
private inductive Reached (G : SimpleGraph V) (P : List V) : List V → Prop
  | base : Reached G P P
  | turn {a b : V} {l r : List V} (old : Reached G P ((a :: l) ++ b :: r))
      (chord : G.Adj a b) : Reached G P ((a :: l).reverse ++ b :: r)

private lemma turn_chain {R : V → V → Prop} (hs : ∀ ⦃x y⦄, R x y → R y x)
    {a b : V} {l r : List V} (h : ((a :: l) ++ b :: r).IsChain R) (hab : R a b) :
    ((a :: l).reverse ++ b :: r).IsChain R := by
  have hr : (a :: l).reverse.IsChain R :=
    List.isChain_reverse.2 (h.left_of_append.imp fun _ _ he => hs he)
  apply hr.append h.right_of_append
  simp only [List.getLast?_reverse, List.head?_cons, Option.mem_some_iff]
  rintro _ rfl _ rfl
  exact hab

private lemma Reached.chain (h : Reached G P L) (hc : P.IsChain G.Adj) : L.IsChain G.Adj := by
  induction h with
  | base => exact hc
  | turn old chord ih => exact turn_chain (R := G.Adj) (fun ⦃_ _⦄ he => he.symm) ih chord

private lemma Reached.perm (h : Reached G P L) : L.Perm P := by
  induction h with
  | base => exact List.Perm.refl _
  | turn old chord ih => exact ((List.reverse_perm _).append_right _).trans ih

private lemma bounded_max {Q : ℕ → Prop} {k N : ℕ} (hq : Q k)
    (hb : ∀ {n}, Q n → n ≤ N) : ∃ m, Q m ∧ ∀ {n}, Q n → n ≤ m := by
  classical
  exact ⟨Nat.findGreatest Q N, Nat.findGreatest_spec (hb hq) hq,
    fun h => Nat.le_findGreatest (hb h) h⟩

private def Longest (G : SimpleGraph V) (P : List V) : Prop :=
  ∀ {q : List V}, q.Nodup → q.IsChain G.Adj → q.length ≤ P.length

private lemma longest_exists [Fintype V] (hne : G ≠ ⊥) :
    ∃ (a b : V) (t : List V), (a :: b :: t).Nodup ∧ (a :: b :: t).IsChain G.Adj ∧
      Longest G (a :: b :: t) := by
  obtain ⟨x, y, hxy⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hne
  let Q (n : ℕ) := ∃ q : List V, q.Nodup ∧ q.IsChain G.Adj ∧ q.length = n
  have h₂ : Q 2 := ⟨[x, y], by simp [hxy.ne], List.isChain_pair.2 hxy, rfl⟩
  have hb {n} : Q n → n ≤ Fintype.card V := by
    rintro ⟨q, hq, _, rfl⟩; exact hq.length_le_card
  obtain ⟨m, ⟨q, hq, hc, rfl⟩, hm⟩ := bounded_max h₂ hb
  have hs := hm h₂
  have hmax : Longest G q := fun h d => hm ⟨_, h, d, rfl⟩
  match q with
  | [] | [_] => simp at hs
  | a :: b :: t => exact ⟨a, b, t, hq, hc, hmax⟩

variable [Fintype V]

open Classical in
private noncomputable def ends (G : SimpleGraph V) (P : List V) : Finset V :=
  univ.filter fun x => ∃ t, Reached G P (x :: t)

private lemma mem_ends {x : V} : x ∈ ends G P ↔ ∃ t, Reached G P (x :: t) := by
  simp [ends]

private lemma head_mem {u r : List V} (hu : u ≠ []) (h : Reached G P (u ++ r)) :
    u.head hu ∈ ends G P := by
  cases u with
  | nil => contradiction
  | cons a l => exact mem_ends.2 ⟨_, h⟩

/-- A symmetric relation on consecutive vertices: a path neighbor of an active end is in `X`. -/
private def Covered (S X : Finset V) (x y : V) : Prop :=
  (x ∈ S → y ∈ X) ∧ (y ∈ S → x ∈ X)

omit [Fintype V] in
/-- Include both path neighbors of each marked vertex, using the original order only. -/
private lemma original_cover (nd : P.Nodup) (S : Finset V) :
    ∃ X : Finset V, S ⊆ X ∧ X.card ≤ 3 * S.card ∧ P.IsChain (Covered S X) := by
  classical
  let nxt (x : V) := (P[P.idxOf x + 1]?).getD x
  let prv (x : V) := (P[P.idxOf x - 1]?).getD x
  let X := S ∪ S.image nxt ∪ S.image prv
  have hS : S ⊆ X := fun _ hx => mem_union_left _ (mem_union_left _ hx)
  refine ⟨X, hS, ?_, ?_⟩
  · have h₁ := card_union_le S (S.image nxt)
    have h₂ := card_union_le (S ∪ S.image nxt) (S.image prv)
    have h₃ : (S.image nxt).card ≤ S.card := card_image_le
    have h₄ : (S.image prv).card ≤ S.card := card_image_le
    dsimp [X]; omega
  · rw [List.isChain_iff_getElem]
    intro i hi
    have he₁ : nxt P[i] = P[i+1] := by
      simp [nxt, nd.idxOf_getElem i (by omega), hi]
    have he₂ : prv P[i+1] = P[i] := by
      simp [prv, nd.idxOf_getElem (i+1) hi, show i < P.length by omega]
    exact ⟨fun hx => mem_union_left _ (mem_union_right _ (he₁ ▸ mem_image_of_mem nxt hx)),
      fun hx => mem_union_right _ (he₂ ▸ mem_image_of_mem prv hx)⟩

/-- The vertex just before a pivot becomes an active end. Thus the covering
relation on the old path puts the pivot in `X`. This includes a trivial turn. -/
private lemma pivot_mem {X : Finset V} {a b : V} {l r : List V}
    (h : Reached G P ((a :: l) ++ b :: r)) (hab : G.Adj a b)
    (hc : ((a :: l) ++ b :: r).IsChain (Covered (ends G P) X)) : b ∈ X := by
  have hn : (a :: l).reverse ≠ [] := by simp
  have hnew := head_mem (u := (a :: l).reverse) hn (h.turn hab)
  have he : (a :: l).getLast (by simp) ∈ ends G P := by simpa only [List.head_reverse] using hnew
  exact (hc.rel_getLast_head_of_append (by simp) (by simp)).1 he

/-- Every reachable path still has the covering relation: reversal is harmless,
and the new chord joins two vertices in `X`. -/
private lemma reached_cover {X : Finset V} (hs : ends G P ⊆ X)
    (hc : P.IsChain (Covered (ends G P) X)) (h : Reached G P L) :
    L.IsChain (Covered (ends G P) X) := by
  induction h with
  | base => exact hc
  | turn old chord ih =>
    have hb := pivot_mem old chord ih
    have ha := hs (mem_ends.2 ⟨_, old⟩)
    exact turn_chain (R := Covered (ends G P) X) (fun ⦃_ _⦄ he => ⟨he.2, he.1⟩) ih
      ⟨fun _ => hb, fun _ => ha⟩

private lemma neighborhood (nd : P.Nodup) (ch : P.IsChain G.Adj) (hm : Longest G P) :
    ∃ X : Finset V, ends G P ⊆ X ∧ X.card ≤ 3 * (ends G P).card ∧
      ∀ ⦃x y⦄, x ∈ ends G P → G.Adj x y → y ∈ X := by
  obtain ⟨X, hs, hcard, hc⟩ := original_cover nd (ends G P)
  refine ⟨X, hs, hcard, ?_⟩
  intro x y hx hxy
  obtain ⟨t, ht⟩ := mem_ends.1 hx
  have hy : y ∈ t := by
    by_contra hn
    have hyx : y ∉ x :: t := by simp [hxy.ne.symm, hn]
    have nd' := ht.perm.nodup_iff.2 nd
    have hle := hm (List.nodup_cons.mpr ⟨hyx, nd'⟩) (.cons_cons hxy.symm (ht.chain ch))
    have he := ht.perm.length_eq
    simp only [List.length_cons] at he hle
    omega
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.1 hy
  exact pivot_mem (l := l) ht hxy (reached_cover hs hc ht)

/-- The length of a prefix reversed by some reachable pivot. -/
private def PivotSize (G : SimpleGraph V) (P : List V) (n : ℕ) : Prop :=
  ∃ (a b : V) (l r : List V), Reached G P ((a :: l) ++ b :: r) ∧ G.Adj a b ∧
    (a :: l).length = n

omit [Fintype V] in
private lemma Reached.take_perm {m : ℕ} (hm : ∀ {n}, PivotSize G P n → n ≤ m)
    (h : Reached G P L) : (L.take m).Perm (P.take m) := by
  induction h with
  | base => exact List.Perm.refl _
  | @turn a b l r old chord ih =>
    have hb : (a :: l).length ≤ m := hm ⟨a, b, l, r, old, chord, rfl⟩
    have hb' : (a :: l).reverse.length ≤ m := by simpa only [List.length_reverse] using hb
    refine List.Perm.trans ?_ ih
    simp only [List.take_append, List.take_of_length_le hb', List.take_of_length_le hb,
      List.length_reverse]
    exact ((a :: l).reverse_perm).append_right _

open Classical in
omit [Fintype V] in
private lemma pivot_cycle {a b : V} {l r : List V}
    (nd : ((a :: l) ++ b :: r).Nodup) (ch : ((a :: l) ++ b :: r).IsChain G.Adj)
    (hab : G.Adj a b) (hl : l ≠ []) :
    ∃ c : G.Walk b b, c.IsCycle ∧ (a :: l).toFinset ⊆ c.support.toFinset := by
  have hpre : ((a :: l) ++ [b]).IsChain G.Adj := (List.isChain_split.1 ch).1
  have hnpre : ((a :: l) ++ [b]).Nodup := by
    apply List.Nodup.of_append_left (l₂ := r)
    simpa only [List.append_assoc, List.singleton_append] using nd
  let q : G.Walk a b := (Walk.ofSupport ((a :: l) ++ [b]) (by simp) hpre).copy
    (by simp) (by simp)
  have hsup : q.support = (a :: l) ++ [b] :=
    (Walk.support_copy _ _ _).trans (Walk.support_ofSupport _ hpre)
  have hpath : q.IsPath := Walk.IsPath.mk' (hsup ▸ hnpre)
  have hlen := q.length_support
  rw [hsup] at hlen
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hpos := List.length_pos_iff_ne_nil.mpr hl
  refine ⟨Walk.cons hab.symm q, Walk.isCycle_iff_isPath_tail_and_le_length.2 ⟨?_, ?_⟩, ?_⟩
  · rw [Walk.tail_cons]
    exact (Walk.isPath_copy q _ _).2 hpath
  · simp only [Walk.length_cons]; omega
  · intro x hx
    simp only [Walk.support_cons, List.mem_toFinset, List.mem_cons, hsup, List.mem_append]
    exact Or.inr (Or.inl (List.mem_cons.1 (List.mem_toFinset.mp hx)))

open Classical in
/-- All the reachable ends are on one common simple cycle, except for the case
of a singleton end. In that case it is explicitly nonisolated. -/
private lemma common_cycle_or_single {a b : V} {t : List V}
    (nd : (a :: b :: t).Nodup) (ch : (a :: b :: t).IsChain G.Adj) :
    (∃ x y, G.Adj x y ∧ ends G (a :: b :: t) ⊆ {x}) ∨
    (∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ ends G (a :: b :: t) ⊆ c.support.toFinset) := by
  let P := a :: b :: t
  have h₁ : PivotSize G P 1 := ⟨a, b, [], t, .base, ch.rel, rfl⟩
  have bound {n} : PivotSize G P n → n ≤ P.length := by
    rintro ⟨u, v, l, r, old, _, rfl⟩
    rw [← old.perm.length_eq, List.length_append]; omega
  obtain ⟨m, ⟨u, v, l, r, old, chord, he⟩, hm⟩ := bounded_max h₁ bound
  have hs : ends G P ⊆ (u :: l).toFinset := by
    intro x hx
    obtain ⟨q, hq⟩ := mem_ends.1 hx
    have hp := (hq.take_perm hm).trans (old.take_perm hm).symm
    rw [← he, List.take_append_length] at hp
    exact List.mem_toFinset.2 (hp.mem_iff.1 (by simp))
  cases l with
  | nil => exact Or.inl ⟨u, v, chord, by simpa using hs⟩
  | cons w l =>
    obtain ⟨c, hc, hc'⟩ := pivot_cycle (old.perm.nodup_iff.2 nd) (old.chain ch) chord (by simp)
    exact Or.inr ⟨v, c, hc, hs.trans hc'⟩

private lemma small_weight {d : ℕ} (hd : 0 < d) : weight d < 1 := by
  have h₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog : 1 < Real.log ((d : ℝ) + 2) :=
    (Real.lt_log_iff_exp_lt (by positivity)).2 (Real.exp_one_lt_three.trans_le (by linarith))
  have hprod : 1 < ((d : ℝ) + 1) * (Real.log ((d : ℝ) + 2)) ^ 2 :=
    one_lt_mul_of_lt_of_le (by linarith) (one_lt_pow₀ hlog (by decide : 2 ≠ 0)).le
  exact (div_lt_one (zero_lt_one.trans hprod)).2 hprod

open Classical in
private lemma sum_weight_mono (G : SimpleGraph V) {S X : Finset V} (hs : S ⊆ X) :
    ∑ v ∈ S, weight (G.degree v) ≤ ∑ v ∈ X, weight (G.degree v) := by
  apply sum_le_sum_of_subset_of_nonneg hs
  intro x _ _
  unfold weight
  positivity

end Rotation

open Rotation in
/-- A graph with an edge has either a heavy simple cycle or a nonempty, light
set of rotation ends whose full stars fit in at most three times as many vertices. -/
theorem rotationStep {V : Type*} [Fintype V] (G : SimpleGraph V) (hne : G ≠ ⊥) :
    Heavy G ∨ LightSet G := by
  classical
  by_cases heavy : Heavy G
  · exact Or.inl heavy
  right
  obtain ⟨a, b, t, nd, ch, hm⟩ := longest_exists hne
  let S := ends G (a :: b :: t)
  have ha : a ∈ S := mem_ends.2 ⟨_, .base⟩
  obtain ⟨X, hs, hc, hn⟩ := neighborhood nd ch hm
  refine ⟨S, X, ⟨a, ha⟩, hs, hc, hn, ?_⟩
  rcases common_cycle_or_single nd ch with ⟨x, y, hxy, hx⟩ | ⟨v, c, hcy, hx⟩
  · have hsum := sum_weight_mono G hx
    rw [sum_singleton] at hsum
    exact hsum.trans_lt (small_weight ((G.degree_pos_iff_exists_adj x).2 ⟨y, hxy⟩))
  · have hlt : ∑ x ∈ c.support.toFinset, weight (G.degree x) < 1 :=
      lt_of_not_ge fun hge => heavy ⟨v, c, hcy, hge⟩
    exact (sum_weight_mono G hx).trans_lt hlt

end EGSolve
