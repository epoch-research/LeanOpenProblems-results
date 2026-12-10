import Submission.Interfaces
import Submission.KernelPath

/-! List-path facts for the bounded-circumference separator. Lists are oriented
with the moving end of a Pósa rotation at the head. -/
namespace EG184.CircSep

open Finset Kernel

/-- Reversing a path between its two specified ends preserves its edge set. -/
private lemma walk_flip (a b : ℕ) (u : List ℕ) :
    walkE b (u.reverse ++ [a]) = walkE a (u ++ [b]) := by
  induction u generalizing a with
  | nil => simp [Sym2.eq_swap (a := b) (b := a)]
  | cons c u ih =>
    rw [List.reverse_cons, walk_snoc, finish_snoc, ih]
    simp [Sym2.eq_swap (a := c) (b := a)]

/-- Reverse `a ... b` at the pivot `y`, leaving the suffix from `y` fixed. -/
inductive Reach (E : ES) (p : List ℕ) : List ℕ → Prop
  | start : Reach E p p
  | turn {a b y : ℕ} {u t : List ℕ} : Reach E p (a :: (u ++ b :: y :: t)) →
      s(a,y) ∈ E → Reach E p (b :: (u.reverse ++ a :: y :: t))

private lemma turn_perm (a b y : ℕ) (u t : List ℕ) :
    (b :: (u.reverse ++ a :: y :: t)).Perm (a :: (u ++ b :: y :: t)) := by
  simpa [List.reverse_append, List.reverse_cons, List.append_assoc] using
    (List.reverse_perm (a :: (u ++ [b]))).append_right (y :: t)

lemma Reach.perm {E : ES} {p q : List ℕ} (h : Reach E p q) : q.Perm p := by
  induction h with
  | start => exact .refl _
  | turn _ _ ih => exact (turn_perm ..).trans ih

lemma pivot_edge (a b y : ℕ) (u t : List ℕ) :
    s(b,y) ∈ walkE a (u ++ b :: y :: t) := by rw [walk_cut]; simp

lemma turn_edges (a b y : ℕ) (u t : List ℕ) :
    walkE b (u.reverse ++ a :: y :: t) ⊆ insert s(a,y) (walkE a (u ++ b :: y :: t)) := by
  rw [walk_cut, walk_cut a, walk_flip, walk_cons, walk_cons]
  intro e he
  simp only [mem_union, mem_insert] at he ⊢
  tauto

lemma Reach.edges {E : ES} {p q : List ℕ} (h : Reach E p q) (he : pathEdges p ⊆ E) :
    pathEdges q ⊆ E := by
  induction h with
  | start => exact he
  | turn _ hadj ih => exact (turn_edges ..).trans (insert_subset hadj ih)

/-- Close the initial segment at a neighbour of the head. Once it has at
least two steps, the circumference bounds its number of vertices. -/
private lemma close_bound {E : ES} {L a y : ℕ} {u t : List ℕ}
    (hc : ∀ C ⊆ E, Circ C → C.card ≤ L) (hn : (a :: (u ++ y :: t)).Nodup)
    (he : walkE a (u ++ y :: t) ⊆ E) (hadj : s(a,y) ∈ E) (hd : 2 ≤ (u ++ [y]).length) :
    u.length + 2 ≤ L := by
  have hn' : (a :: (u ++ [y])).Nodup :=
    ((((List.nil_sublist t).cons_cons y).append_left u).cons_cons a).nodup hn
  rw [walk_cut] at he
  have hseg : walkE a (u ++ [y]) ⊆ E := subset_union_left.trans he
  have hclose : s(finish a (u ++ [y]),a) ∈ E := by rw [finish_snoc]; exact swap_mem.mp hadj
  have hC : Circ (circEdges a (u ++ [y])) := ⟨a, _, hn', hd, rfl⟩
  have hEq : circEdges a (u ++ [y]) = insert s(finish a (u ++ [y]),a) (walkE a (u ++ [y])) :=
    walk_snoc ..
  have hsub : circEdges a (u ++ [y]) ⊆ E := by rw [hEq]; exact insert_subset hclose hseg
  have hk := hc _ hsub hC
  rw [hEq, card_insert_of_notMem (closing_fresh hn' hd), walk_card hn'] at hk
  simp at hk; omega

private lemma take_reverse_prefix (v w : List ℕ) {L : ℕ} (h : v.length ≤ L) :
    ((v.reverse ++ w).take L).toFinset = ((v ++ w).take L).toFinset := by
  simp only [List.take_append, List.length_reverse]
  rw [List.take_of_length_le (l := v.reverse) (by simpa using h), List.take_of_length_le h]
  simp

/-- All rotations are confined to one window of `L` vertices. -/
lemma Reach.window {E : ES} {L : ℕ} {p q : List ℕ} (h : Reach E p q)
    (hc : ∀ C ⊆ E, Circ C → C.card ≤ L) (hn : p.Nodup) (he : pathEdges p ⊆ E) :
    (q.take L).toFinset = (p.take L).toFinset := by
  induction h with
  | start => rfl
  | @turn a b y u t hr hadj ih =>
    have hlen := close_bound (u := u ++ [b]) (t := t) hc
      (by simpa using hr.perm.nodup_iff.mpr hn) (by simpa using hr.edges he) hadj (by simp)
    have hw : (a :: (u ++ [b])).length ≤ L := by simp at hlen ⊢; omega
    exact (by simpa [List.reverse_append, List.reverse_cons, List.append_assoc] using
      take_reverse_prefix (a :: (u ++ [b])) (y :: t) hw :
      ((b :: (u.reverse ++ a :: y :: t)).take L).toFinset = _).trans ih

private lemma head_degree (a : ℕ) (l : List ℕ) (hn : (a :: l).Nodup) :
    (nb (walkE a l) a).card ≤ 1 := by
  cases l with
  | nil => simp [nb, verts]
  | cons b t =>
    suffices nb (walkE a (b :: t)) a ⊆ {b} from (card_le_card this).trans (by simp)
    intro y hy
    have he := mem_nb.mp hy
    rw [walk_cons] at he
    rcases mem_insert.mp he with he | he
    · exact mem_singleton.mpr (Sym2.congr_right.mp he)
    · exact (hn.notMem (walk_vertices he (Sym2.mem_mk_left ..))).elim

/-- Each vertex has at most two neighbours along the original simple path. -/
lemma path_degree (a z : ℕ) (l : List ℕ) (hn : (a :: l).Nodup) :
    (nb (walkE a l) z).card ≤ 2 := by
  induction l generalizing a with
  | nil => simp [nb, verts]
  | cons b t ih =>
    by_cases hza : z = a
    · subst z; exact (head_degree a _ hn).trans (by decide)
    by_cases hzb : z = b
    · subst z
      have hs : nb (walkE a (b :: t)) b ⊆ insert a (nb (walkE b t) b) := by
        intro y hy
        have he := mem_nb.mp hy
        rw [walk_cons] at he
        rcases mem_insert.mp he with he | he
        · rw [Sym2.eq_swap (a := a) (b := b)] at he
          exact mem_insert.mpr (.inl (Sym2.congr_right.mp he))
        · exact mem_insert_of_mem (mem_nb.mpr he)
      have hh := head_degree b t hn.tail
      exact (card_le_card hs).trans ((card_insert_le ..).trans (by omega))
    · suffices nb (walkE a (b :: t)) z ⊆ nb (walkE b t) z from (card_le_card this).trans (ih b hn.tail)
      intro y hy
      have he := mem_nb.mp hy
      rw [walk_cons] at he
      rcases mem_insert.mp he with he | he
      · have hz : z ∈ s(a,b) := he ▸ Sym2.mem_mk_left z y
        exact ((Sym2.mem_iff.mp hz).elim hza hzb).elim
      · exact mem_nb.mpr he

end EG184.CircSep
