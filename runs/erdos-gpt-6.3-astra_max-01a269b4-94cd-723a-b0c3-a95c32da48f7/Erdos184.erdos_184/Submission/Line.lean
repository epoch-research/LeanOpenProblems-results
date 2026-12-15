import Submission.Edges

/-!
## Paths and cycles

`Line a b A P` is a simple path from `a` to `b` with vertex set `A` and edge set
`P`. We use this relational formulation to keep the sets visible when splicing
and rotating paths. The zero-edge path is allowed.
-/

namespace EG
open Finset

variable {V : Type*} [DecidableEq V]

inductive Line : V → V → Finset V → ES V → Prop
  | nil (a : V) : Line a a {a} ∅
  | cons {a b c : V} {A : Finset V} {P : ES V} (h : a ∉ A) (p : Line b c A P) :
      Line a c (insert a A) (insert s(a,b) P)

variable {a b c d x y z : V} {A B : Finset V} {P Q : ES V}

namespace Line
lemma first (p : Line a b A P) : a ∈ A := by cases p <;> simp
lemma last (p : Line a b A P) : b ∈ A := by
  induction p with
  | nil => simp
  | cons _ _ ih => exact mem_insert_of_mem ih

lemma on (p : Line a b A P) : On P A := by
  induction p with
  | nil => simp [On]
  | @cons a b c A P h p ih =>
    intro x y e
    rcases mem_insert.mp e with eq | eq
    · have hn : a ≠ b := by rintro rfl; exact h p.first
      rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
      · exact ⟨mem_insert_self .., mem_insert_of_mem p.first, hn⟩
      · exact ⟨mem_insert_of_mem p.first, mem_insert_self .., hn.symm⟩
    · exact (ih.mono (subset_insert ..)) eq

lemma card (p : Line a b A P) : P.card + 1 = A.card := by
  induction p with
  | nil => simp
  | cons h p ih => rw [card_insert_of_notMem (p.on.notMem h), card_insert_of_notMem h, ih]

lemma trivial (p : Line a a A P) : A = {a} ∧ P = ∅ := by
  cases p with
  | nil => simp
  | cons h p => exact (h p.last).elim

lemma ne (p : Line a b A P) (h : 1 < A.card) : a ≠ b := by
  rintro rfl
  simp [p.trivial.1] at h

lemma first_adj (p : Line a b A P) (h : 1 < A.card) : ∃ x, s(a,x) ∈ P := by
  cases p with
  | nil => simp at h
  | cons _ _ => exact ⟨_, mem_insert_self ..⟩

lemma snoc (p : Line a b A P) (h : c ∉ A) : Line a c (insert c A) (insert s(b,c) P) := by
  induction p with
  | nil a =>
    rw [show ({c,a} : Finset V) = {a,c} by ext; simp [or_comm]]
    exact cons (by simpa [ne_comm] using h) (.nil _)
  | @cons a b d A P ha p ih =>
    rw [insert_comm, insert_comm s(d,c)]
    simp only [mem_insert, not_or] at h
    exact cons (by simp [Ne.symm h.1, ha]) (ih h.2)

lemma rev (p : Line a b A P) : Line b a A P := by
  induction p with
  | nil => exact .nil _
  | cons h p ih => rw [Sym2.eq_swap]; exact ih.snoc h

lemma one (h : a ≠ b) : Line a b {a,b} {s(a,b)} :=
  .cons (by simpa using h) (.nil _)

/-- Join disjoint paths by a new edge. -/
lemma join (p : Line a b A P) (q : Line c d B Q) (h : Disjoint A B) :
    Line a d (A ∪ B) (insert s(b,c) (P ∪ Q)) := by
  induction p with
  | nil =>
    rw [empty_union, singleton_union]
    exact .cons (by simpa using h) q
  | cons ha p ih =>
    obtain ⟨hb,h'⟩ := disjoint_insert_left.mp h
    rw [insert_union, insert_union, insert_comm]
    exact .cons (by simp [ha, hb]) (ih h')

/-- Concatenation with a common end. -/
lemma concat (p : Line a b A P) (q : Line b c B Q)
    (h : ∀ z ∈ A, z ∈ B → z = b) : Line a c (A ∪ B) (P ∪ Q) := by
  induction p with
  | nil => rw [singleton_union, insert_eq_of_mem q.first, empty_union]; exact q
  | @cons x y b A P hx p ih =>
    have hn : x ∉ B := fun e => hx ((h x (mem_insert_self ..) e).symm ▸ p.last)
    rw [insert_union, insert_union]
    exact .cons (by simp [hx, hn]) (ih q fun z hz => h z (mem_insert_of_mem hz))

/-- Splitting just after a specified vertex. -/
lemma split (p : Line a b A P) (hz : z ∈ A) (hne : z ≠ b) :
    ∃ w L R F G, Line a z L F ∧ Line w b R G ∧ Disjoint L R ∧
      A = L ∪ R ∧ P = insert s(z,w) (F ∪ G) := by
  induction p with
  | nil => simp_all
  | @cons a x b A P ha p ih =>
    rcases mem_insert.mp hz with rfl|hz
    · exact ⟨x, _, _, _, _, .nil _, p, by simpa using ha, by simp, by simp⟩
    · obtain ⟨w,L,R,F,G,l,r,d,rfl,rfl⟩ := ih hz hne
      simp only [mem_union, not_or] at ha
      refine ⟨_,_,_,_,_, l.cons ha.1, r, disjoint_insert_left.mpr ⟨ha.2,d⟩, ?_, ?_⟩
      · rw [insert_union]
      · rw [insert_union, insert_comm]

/-- The elementary rotation: delete the first edge from `z` towards `b`,
    and replace it by `zb`. -/
lemma rotate (p : Line a b A P) (hz : z ∈ A) (hne : z ≠ b) :
    ∃ w, s(z,w) ∈ P ∧ Line a w A (insert s(z,b) (P.erase s(z,w))) := by
  obtain ⟨w,L,R,F,G,l,r,d,rfl,rfl⟩ := p.split hz hne
  refine ⟨w, mem_insert_self .., ?_⟩
  have h : s(z,w) ∉ F ∪ G := by
    rw [mem_union, not_or]
    exact ⟨l.on.notMem' (disjoint_left.mp d · r.first),
           r.on.notMem (disjoint_left.mp d l.last)⟩
  rw [erase_insert h]
  exact l.join r.rev d

lemma first_nb (p : Line a b A P) : deg P a ≤ 1 := by
  cases p with
  | nil => simp
  | @cons a b c A P ha p =>
    have h : nb (insert s(a,b) P) a ⊆ {b} := by
      intro y hy
      simp only [mem_nb, mem_insert, Sym2.congr_right] at hy
      exact mem_singleton.mpr (hy.resolve_right (p.on.notMem ha))
    exact (card_le_card h).trans (by simp)

lemma deg_le (p : Line a b A P) (x : V) : deg P x ≤ 2 := by
  induction p with
  | nil => simp
  | @cons a b c A P ha p ih =>
    by_cases hx : x = a
    · subst x; exact (p.cons ha).first_nb.trans (by decide)
    by_cases hy : x = b
    · subst x
      have h : nb (insert s(a,b) P) b ⊆ insert a (nb P b) := by
        intro y hy
        simp only [mem_nb, mem_insert, Sym2.eq_iff] at hy ⊢
        tauto
      exact (card_le_card h).trans ((card_insert_le ..).trans (Nat.add_le_add_right p.first_nb _))
    · have h : nb (insert s(a,b) P) x ⊆ nb P x := by
        intro y; simp [hx, hy]
      exact (card_le_card h).trans ih

lemma outside (p : Line a b A P) (h : 2 < A.card) : s(a,b) ∉ P := by
  cases p with
  | nil => simp
  | @cons a b c A P ha p =>
    have hb := p.ne (by rw [card_insert_of_notMem ha] at h; omega)
    rw [mem_insert, Sym2.congr_right]
    exact not_or.mpr ⟨hb.symm,p.on.notMem ha⟩

lemma incident (p : Line a b A P) (h : x ∈ A) (hc : 1 < A.card) : ∃ y, s(x,y) ∈ P := by
  by_cases h' : x = b
  · subst x; exact p.rev.first_adj hc
  obtain ⟨w,e,_⟩ := p.rotate h h'
  exact ⟨w,e⟩

lemma vertices (p : Line a b A P) (hc : 1 < A.card) : vs P = A := by
  refine Subset.antisymm p.on.vs_sub fun x hx => ?_
  exact mem_vs.mpr (p.incident hx hc)
end Line

/-- A cycle on precisely the vertices `A`. -/
inductive Circuit (A : Finset V) : ES V → Prop
  | close {a b : V} {P : ES V} (p : Line a b A P) (h : 3 ≤ A.card) :
      Circuit A (insert s(a,b) P)

namespace Circuit
lemma size (c : Circuit A P) : 3 ≤ A.card := by cases c; assumption
lemma card (c : Circuit A P) : P.card = A.card := by
  cases c with
  | close p h => rw [card_insert_of_notMem (p.outside h), p.card]
lemma on (c : Circuit A P) : On P A := by
  cases c with
  | @close a b P p h =>
    intro x y he
    rcases mem_insert.mp he with he|he
    · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨p.first,p.last,p.ne (by omega)⟩
      · exact ⟨p.last,p.first,(p.ne (by omega)).symm⟩
    · exact p.on he
lemma incident (c : Circuit A P) (h : x ∈ A) : ∃ y, s(x,y) ∈ P := by
  cases c with
  | close p h' =>
    obtain ⟨y,e⟩ := p.incident h (by omega)
    exact ⟨_,mem_insert_of_mem e⟩
lemma vertices (c : Circuit A P) : vs P = A :=
  Subset.antisymm c.on.vs_sub (fun _ hx => mem_vs.mpr (c.incident hx))
lemma sub (c : Circuit A P) {U} (g : On P U) : A ⊆ U := c.vertices ▸ g.vs_sub

/-- A pair of internally disjoint paths, one with at least two edges. -/
lemma of_pair (p : Line a b A P) (q : Line a b B Q) (hq : 3 ≤ B.card)
    (h : ∀ z ∈ A, z ∈ B → z = a ∨ z = b) : Circuit (A ∪ B) (P ∪ Q) := by
  cases p with
  | nil => exact (q.ne (by omega) rfl).elim
  | @cons a x b A P ha p =>
    have l := p.concat q.rev (by
      intro z hz he
      exact (h z (mem_insert_of_mem hz) he).resolve_left (fun r => ha (r ▸ hz)))
    have he : insert a A ∪ B = A ∪ B := by
      rw [insert_union, insert_eq_of_mem (mem_union_right _ q.first)]
    rw [he, insert_union, Sym2.eq_swap]
    exact close l (hq.trans (card_le_card subset_union_right))
end Circuit

end EG
