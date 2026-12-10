import Submission.Defs

/-!
# Pósa rotations of a longest path

The attainable terminal vertices have small external neighborhood and, unless
there is a vertex of degree at most one, lie together on a cycle.
-/

open SimpleGraph
open scoped Classical

namespace EG184
namespace Posa

variable {V : Type*}

/- We index a path of length `n` by `0, ..., n`. Values of its vertex
function outside this interval are irrelevant. -/

private def Chain (S : V → V → Prop) (n : ℕ) (p : ℕ → V) : Prop :=
  ∀ i, i < n → S (p i) (p (i+1))

private structure SeqPath (G : SimpleGraph V) (n : ℕ) (p : ℕ → V) : Prop where
  inj : ∀ {i j}, i ≤ n → j ≤ n → p i = p j → i = j
  chain : Chain G.Adj n p

private def Visits (n : ℕ) (p : ℕ → V) (v : V) : Prop := ∃ i ≤ n, p i = v

private lemma exists_longest [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ n p, SeqPath G n p ∧ ∀ q, ¬ SeqPath G (n+1) q := by
  classical
  let P := fun n => ∃ p, SeqPath G n p
  have h₀ : P 0 := by
    refine ⟨fun _ => Classical.choice ‹Nonempty V›, ⟨?_, ?_⟩⟩
    · intros; omega
    · intro i hi; omega
  let n := Nat.findGreatest P (Fintype.card V)
  obtain ⟨p, hp⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card V)) h₀
  refine ⟨n, p, hp, ?_⟩
  intro q hq
  let f : Fin (n+1+1) → V := fun i => q i.val
  have hf : Function.Injective f := fun i j h => Fin.ext (hq.inj (by omega) (by omega) h)
  have hb := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hb
  have hh : n+1 ≤ n := Nat.le_findGreatest (by omega : n+1 ≤ Fintype.card V) (⟨q,hq⟩ : P (n+1))
  omega

/-- A neighbor of the terminal vertex of a longest path is already on the path. -/
private lemma terminal_neighbor {G : SimpleGraph V} {n : ℕ} {q : ℕ → V}
    (hm : ∀ p, ¬ SeqPath G (n+1) p) (hq : SeqPath G n q) {y : V}
    (hy : G.Adj (q n) y) : ∃ i < n, q i = y := by
  classical
  have hvisit : Visits n q y := by
    by_contra hn
    let f := fun i => if i = n+1 then y else q i
    apply hm f
    constructor
    · intro i j hi hj hij
      by_cases ei : i = n+1 <;> by_cases ej : j = n+1
      · omega
      · exact False.elim (hn ⟨j, by omega, (by simpa [f,ei,ej] using hij.symm)⟩)
      · exact False.elim (hn ⟨i, by omega, (by simpa [f,ei,ej] using hij)⟩)
      · exact hq.inj (by omega) (by omega) (by simpa [f,ei,ej] using hij)
    · intro i hi
      by_cases h : i = n
      · subst i; simpa [f] using hy
      · have hi' : i < n := by omega
        simpa [f, h, show i ≠ n+1 by omega] using hq.chain i hi'
  obtain ⟨i,hi,he⟩ := hvisit
  exact ⟨i, lt_of_le_of_ne hi (fun h => hy.ne (h ▸ he)), he⟩

/-- The index permutation that reverses the suffix strictly after `k`. -/
private def twist (n k i : ℕ) : ℕ := if i ≤ k then i else n+k+1-i

private lemma twist_le {i k n : ℕ} (hi : i ≤ n) : twist n k i ≤ n := by
  unfold twist; split <;> omega

private lemma twist_twice {i k n : ℕ} (hi : i ≤ n) : twist n k (twist n k i) = i := by
  simp only [twist]; split_ifs <;> omega

private lemma twist_end {k n : ℕ} (hk : k < n) : twist n k n = k+1 := by
  rw [twist, if_neg (Nat.not_le_of_lt hk)]; omega

/-- Reversing the suffix preserves a chain of any symmetric relation, provided
that relation holds on the single new edge. -/
private lemma chain_turn {S : V → V → Prop} (sym : ∀ {a b}, S a b → S b a)
    {n k : ℕ} {p : ℕ → V} (hp : Chain S n p) (ha : S (p k) (p n)) :
    Chain S n (p ∘ twist n k) := by
  intro i hi
  change S (p (twist n k i)) (p (twist n k (i+1)))
  rcases lt_trichotomy i k with h | rfl | h
  · simpa [twist, h.le, h] using hp i hi
  · simpa [twist] using ha
  · have h₁ : n+k+1-(i+1) < n := by omega
    have h₂ : n+k+1-(i+1)+1 = n+k+1-i := by omega
    simpa only [twist, if_neg (show ¬i ≤ k by omega), if_neg (show ¬i+1 ≤ k by omega), h₂]
      using sym (hp _ h₁)

/-- Paths obtainable from `p` by Pósa rotations about a neighbor of the
current terminal vertex. The initial vertex stays fixed. -/
private inductive Reach (G : SimpleGraph V) (n : ℕ) (p : ℕ → V) : (ℕ → V) → Prop
  | base : Reach G n p p
  | turn {q : ℕ → V} (prev : Reach G n p q) (k : ℕ) (hk : k < n)
      (adj : G.Adj (q k) (q n)) : Reach G n p (q ∘ twist n k)

private lemma reach_path {G : SimpleGraph V} {n : ℕ} {p q : ℕ → V}
    (hp : SeqPath G n p) (h : Reach G n p q) : SeqPath G n q := by
  induction h with
  | base => exact hp
  | turn prev k hk adj ih =>
    refine ⟨?_, chain_turn (fun h => h.symm) ih.chain adj⟩
    intro i j hi hj hij
    have he := ih.inj (twist_le hi) (twist_le hj) hij
    simpa only [twist_twice hi, twist_twice hj] using congrArg (twist n k) he

private lemma reach_visits {G : SimpleGraph V} {n : ℕ} {p q : ℕ → V}
    (h : Reach G n p q) (v : V) : Visits n q v ↔ Visits n p v := by
  induction h with
  | base => rfl
  | @turn q prev k hk ha ih =>
    refine Iff.trans ⟨?_, ?_⟩ ih
    · rintro ⟨i,hi,hv⟩; exact ⟨twist n k i, twist_le hi, hv⟩
    · rintro ⟨i,hi,hv⟩
      exact ⟨twist n k i, twist_le hi, by simpa only [Function.comp_apply,twist_twice hi] using hv⟩

private noncomputable def terminals [Fintype V] (G : SimpleGraph V) (n : ℕ) (p : ℕ → V) : Finset V :=
  Finset.univ.filter (fun v => ∃ q, Reach G n p q ∧ q n = v)

private lemma mem_terminals [Fintype V] {G : SimpleGraph V} {n : ℕ} {p : ℕ → V} {v : V} :
    v ∈ terminals G n p ↔ ∃ q, Reach G n p q ∧ q n = v := by simp [terminals]

private lemma reach_terminal [Fintype V] {G : SimpleGraph V} {n : ℕ} {p q : ℕ → V}
    (h : Reach G n p q) : q n ∈ terminals G n p := mem_terminals.mpr ⟨q, h, rfl⟩

private lemma pivot_successor [Fintype V] {G : SimpleGraph V} {n k : ℕ} {p q : ℕ → V}
    (h : Reach G n p q) (hk : k < n) (ha : G.Adj (q k) (q n)) : q (k+1) ∈ terminals G n p := by
  simpa only [Function.comp_apply, twist_end hk] using reach_terminal (h.turn k hk ha)

/-- An index no larger than any available pivot is never moved. -/
private lemma reach_prefix {G : SimpleGraph V} {n t : ℕ} {p q : ℕ → V}
    (hmin : ∀ {s}, Reach G n p s → ∀ k, k < n → G.Adj (s k) (s n) → t ≤ k)
    (h : Reach G n p q) {i : ℕ} (hi : i ≤ t) : q i = p i := by
  induction h with
  | base => rfl
  | turn prev k hk ha ih =>
    simpa only [Function.comp_apply, twist, if_pos (hi.trans (hmin prev k hk ha))] using ih

/-- Neither orientation of the edge joins `y` to a terminal. -/
private def Avoid (y : V) (R : Finset V) (a b : V) : Prop :=
  (a = y → b ∉ R) ∧ (b = y → a ∉ R)

/-- If initially `y` has no path-neighbor in `R`, it never acquires one:
the pivot is already next to a new terminal, and the old terminal is not `y`. -/
private lemma reach_avoids [Fintype V] {G : SimpleGraph V} {n : ℕ} {p q : ℕ → V} {y : V}
    (hy : y ∉ terminals G n p) (hbase : Chain (Avoid y (terminals G n p)) n p)
    (h : Reach G n p q) : Chain (Avoid y (terminals G n p)) n q := by
  induction h with
  | base => exact hbase
  | turn prev k hk ha ih =>
    apply chain_turn (fun h => ⟨h.2, h.1⟩) ih
    constructor
    · intro he; exact False.elim ((ih k hk).1 he (pivot_successor prev hk ha))
    · intro he; exact False.elim (hy (he ▸ reach_terminal prev))

private lemma terminals_small [Fintype V] {G : SimpleGraph V} {n : ℕ} {p : ℕ → V}
    (hp : SeqPath G n p) (hm : ∀ q, ¬ SeqPath G (n+1) q) :
    let R := terminals G n p
    (R.biUnion (fun x => G.neighborFinset x) \ R).card ≤ 2 * R.card := by
  classical
  let R := terminals G n p
  change (R.biUnion (fun x => G.neighborFinset x) \ R).card ≤ 2 * R.card
  let I := (Finset.range (n+1)).filter (fun i => p i ∈ R)
  have hI {i} : i ∈ I ↔ i ≤ n ∧ p i ∈ R := by
    simp only [I, Finset.mem_filter, Finset.mem_range_succ_iff]
  have hcard : I.card ≤ R.card := Finset.card_le_card_of_injOn p
    (fun _ hi => (hI.mp hi).2) (fun _ hi _ hj => hp.inj (hI.mp hi).1 (hI.mp hj).1)
  let B := I.image (fun i => p (i-1))
  let C := I.image (fun i => p (i+1))
  have hsub : R.biUnion (fun x => G.neighborFinset x) \ R ⊆ B ∪ C := by
    intro y hy
    obtain ⟨hyA, hyR⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨r,hr,ha⟩ := Finset.mem_biUnion.mp hyA
    obtain ⟨q,hq,rfl⟩ := mem_terminals.mp hr
    have hadj := (G.mem_neighborFinset _ _).mp ha
    obtain ⟨k,hk,he⟩ := terminal_neighbor hm (reach_path hp hq) hadj
    have ha' : G.Adj (q k) (q n) := he ▸ hadj.symm
    by_contra hout
    have hbase : Chain (Avoid y R) n p := by
      intro i hi
      constructor
      · intro hiy hR
        apply hout; apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨i+1, hI.mpr ⟨by omega,hR⟩, by simpa using hiy⟩
      · intro hiy hR
        apply hout; apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨i, hI.mpr ⟨hi.le,hR⟩, hiy⟩
    exact (reach_avoids hyR hbase hq k hk).1 he (pivot_successor hq hk ha')
  calc
    _ ≤ (B ∪ C).card := Finset.card_le_card hsub
    _ ≤ B.card + C.card := Finset.card_union_le B C
    _ ≤ I.card + I.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ 2 * R.card := by omega

/-- Close the suffix starting at a pivot. Two or more edges on the suffix
ensure that the closing edge gives a cycle, not a doubled edge. -/
private lemma suffix_cycle {G : SimpleGraph V} {n k : ℕ} {q : ℕ → V}
    (hq : SeqPath G n q) (hk : k+1 < n) (ha : G.Adj (q k) (q n)) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ ∀ i, k ≤ i → i ≤ n → q i ∈ w.support := by
  let f : Fin (n-k+1) → V := fun j => q (k+j.val)
  let l := List.ofFn f
  have hlen : l.length = n-k+1 := List.length_ofFn
  have hne : l ≠ [] := by intro he; rw [he, List.length_nil] at hlen; omega
  have hc : l.IsChain G.Adj := by
    apply List.isChain_ofFn.mpr
    intro i hi; exact hq.chain (k+i) (by omega)
  have hn : l.Nodup := by
    apply List.nodup_ofFn.mpr
    intro i j he
    have he' : k+i.val = k+j.val := hq.inj (by omega) (by omega) he
    exact Fin.ext (by omega)
  let w := Walk.ofSupport l hne hc
  have hs : w.support = l := Walk.support_ofSupport hne hc
  have hhead : l.head hne = q k := by simp [l, f]
  have hlast : l.getLast hne = q n := by
    change (List.ofFn f).getLast _ = q n
    rw [List.getLast_ofFn_succ]
    exact congrArg q (Nat.add_sub_of_le (by omega))
  have hadj : G.Adj (l.getLast hne) (l.head hne) := by rw [hlast,hhead]; exact ha.symm
  refine ⟨_, .cons hadj w, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,?_⟩,?_⟩
  · rw [Walk.tail_cons]
    apply (Walk.isPath_copy _ _ _).mpr
    apply (Walk.isPath_def w).mpr
    rw [hs]; exact hn
  · rw [Walk.length_cons]; have hw := w.length_support; rw [hs, hlen] at hw; omega
  · intro i hki hin
    apply List.mem_cons_of_mem
    rw [hs]; apply List.mem_ofFn.mpr
    exact ⟨⟨i-k, by omega⟩, congrArg q (Nat.add_sub_of_le hki)⟩

/-- Degree greater than one provides a pivot strictly before the penultimate vertex. -/
private lemma early_pivot [Fintype V] {G : SimpleGraph V} {n : ℕ} {p : ℕ → V}
    (hp : SeqPath G n p) (hm : ∀ q, ¬ SeqPath G (n+1) q) (hd : 1 < G.degree (p n)) :
    ∃ i, i+1 < n ∧ G.Adj (p i) (p n) := by
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1 < (G.neighborFinset (p n)).card from hd)
  have h₁ := (G.mem_neighborFinset _ _).mp ha
  have h₂ := (G.mem_neighborFinset _ _).mp hb
  obtain ⟨i,hi,ea⟩ := terminal_neighbor hm hp h₁
  obtain ⟨j,hj,eb⟩ := terminal_neighbor hm hp h₂
  have hij : i ≠ j := fun h => hab (ea.symm.trans ((congrArg p h).trans eb))
  by_cases h : i+1 < n
  · exact ⟨i, h, ea ▸ h₁.symm⟩
  · exact ⟨j, by omega, eb ▸ h₂.symm⟩

private lemma terminals_cycle [Fintype V] {G : SimpleGraph V} {n : ℕ} {p : ℕ → V}
    (hp : SeqPath G n p) (hm : ∀ q, ¬ SeqPath G (n+1) q) (hd : 1 < G.degree (p n)) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ terminals G n p ⊆ w.support.toFinset := by
  classical
  obtain ⟨j,hj,hja⟩ := early_pivot hp hm hd
  let Pivot (i : ℕ) := i < n ∧ ∃ q, Reach G n p q ∧ G.Adj (q i) (q n)
  have hex : ∃ i, Pivot i := ⟨j, by omega, p, .base, hja⟩
  let t := Nat.find hex
  obtain ⟨ht,q,hq,ha⟩ := (Nat.find_spec hex : Pivot t)
  have hmin : ∀ {s}, Reach G n p s → ∀ k, k < n → G.Adj (s k) (s n) → t ≤ k :=
    fun {s} hs k hk hadj => Nat.find_min' hex (show Pivot k from ⟨hk,s,hs,hadj⟩)
  have htj := hmin Reach.base j (by omega) hja
  obtain ⟨v,w,hw,hall⟩ := suffix_cycle (reach_path hp hq) (by omega : t+1 < n) ha
  refine ⟨v,w,hw,?_⟩
  intro r hr
  obtain ⟨s,hs,rfl⟩ := mem_terminals.mp hr
  have hv : Visits n q (s n) := (reach_visits hq _).mpr ((reach_visits hs _).mp ⟨n,le_rfl,rfl⟩)
  obtain ⟨i,hi,he⟩ := hv
  have hti : t ≤ i := by
    by_contra! hi'
    have he' : s i = s n := (reach_prefix hmin hs hi'.le).trans ((reach_prefix hmin hq hi'.le).symm.trans he)
    have := (reach_path hp hs).inj hi le_rfl he'
    omega
  rw [List.mem_toFinset, ← he]
  exact hall i hti hi

end Posa

open Posa in
/-- Pósa's terminal set lies on a cycle and has small external neighborhood,
unless the graph has a vertex of degree at most one. -/
theorem posa {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (∃ x : V, G.degree x ≤ 1) ∨
      ∃ (R : Finset V) (v : V) (p : G.Walk v v), R.Nonempty ∧
        (R.biUnion (fun x => G.neighborFinset x) \ R).card ≤ 2 * R.card ∧
        p.IsCycle ∧ R ⊆ p.support.toFinset := by
  classical
  by_cases h : ∃ x : V, G.degree x ≤ 1
  · exact Or.inl h
  right
  obtain ⟨n,p,hp,hm⟩ := exists_longest G
  obtain ⟨v,w,hw,hcover⟩ := terminals_cycle hp hm (lt_of_not_ge (fun h' => h ⟨p n,h'⟩))
  exact ⟨terminals G n p, v, w, ⟨p n, reach_terminal Reach.base⟩, terminals_small hp hm, hw, hcover⟩

end EG184
