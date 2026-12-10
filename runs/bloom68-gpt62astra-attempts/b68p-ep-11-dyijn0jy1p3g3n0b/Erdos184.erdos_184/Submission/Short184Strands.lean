import Submission.JobDefs

/-! # Keeping the ordered endpoint type with each short path

A strand carries its two *occurrences* of terminals and their cores. The
constructor that attaches these data preserves the entire multiset of edges.
-/

namespace EG184.Routing.ShortPaths

variable {I V : Type*}

structure Strand (I V : Type*) where
  tag : Col × I × I
  a : V
  m : List V
  b : V

namespace Strand

abbrev col (p : Strand I V) := p.tag.1
abbrev src (p : Strand I V) := p.tag.2.1
abbrev dst (p : Strand I V) := p.tag.2.2
def word (p : Strand I V) := p.a :: (p.m ++ [p.b])
abbrev raw (p : Strand I V) := wordEdges p.word
abbrev tips (p : Strand I V) : Multiset V := {p.a} + {p.b}

@[simp] theorem head (p : Strand I V) : p.word.head? = some p.a := rfl
@[simp] theorem last (p : Strand I V) : p.word.getLast? = some p.b :=
  List.getLast?_concat (l := p.a :: p.m)
@[simp] theorem left_mem (p : Strand I V) : p.a ∈ p.word := List.mem_cons_self ..
@[simp] theorem right_mem (p : Strand I V) : p.b ∈ p.word := by simp [word]

structure Valid (C : I → Finset V) (lab : V → Label) (p : Strand I V) : Prop where
  nodup : p.word.Nodup
  avoids : ∀ z ∈ p.word, (lab z).1 ≠ p.col
  left : p.a ∈ C p.src
  right : p.b ∈ C p.dst

theorem Valid.path {C : I → Finset V} {lab : V → Label} {p : Strand I V} (h : Valid C lab p) :
    path p.word := ⟨h.nodup, by simp [word]⟩

theorem Valid.ne {C : I → Finset V} {lab : V → Label} {p : Strand I V} (h : Valid C lab p) :
    p.a ≠ p.b := fun he ↦ (List.nodup_cons.mp h.nodup).1 (by simp [he])

theorem Valid.nonroute {C : I → Finset V} {lab : V → Label} {p : Strand I V} (h : Valid C lab p)
    {z : V} (hz : z ∈ p.word) : lab z ≠ (p.col,true) := fun he ↦ h.avoids z hz (congrArg Prod.fst he)

end Strand

abbrev raws (A : Multiset (Strand I V)) := A.bind Strand.raw
abbrev ports (A : Multiset (Strand I V)) := A.bind Strand.tips

private theorem annotate_one [Fintype I] {C : I → Finset V} {lab : V → Label} {E : Finset (Sym2 V)}
    {q : Colored V} (h : Clean E lab q) (ht : terminalIn (scope C) q.2) :
    ∃ p : Strand I V, p.word = q.2 ∧ p.Valid C lab := by
  classical
  obtain ⟨c, w⟩ := q
  obtain ⟨⟨hn, hl⟩, _, hav⟩ := h
  change 2 ≤ w.length at hl
  cases w with
  | nil => simp at hl
  | cons a w =>
    rcases w.eq_nil_or_concat' with rfl | ⟨m,b,rfl⟩
    · simp at hl
    have ha := ht.1 a (show some a = some a from rfl)
    have hb := ht.2 b (List.getLast?_concat (l := a :: m) (a := b))
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hb
    exact ⟨⟨(c,i,j),a,m,b⟩, rfl, hn, hav, hi, hj⟩

theorem annotate [Fintype I] (C : I → Finset V) (lab : V → Label) (E : Finset (Sym2 V)) (L : ℕ)
    (P : Multiset (Colored V))
    (hp : ∀ q ∈ P, Clean E lab q ∧ terminalIn (scope C) q.2 ∧ (wordEdges q.2).card ≤ L) :
    ∃ A : Multiset (Strand I V), raws A = coloredSum P ∧
      (∀ p ∈ A, p.Valid C lab ∧ p.raw.card ≤ L) ∧ A.card = P.card := by
  induction P using Multiset.induction with
  | empty => exact ⟨0, rfl, by simp, rfl⟩
  | cons q P ih =>
    obtain ⟨⟨hq, ht, hl⟩, hP⟩ := Multiset.forall_mem_cons.mp hp
    obtain ⟨p, he, hv⟩ := annotate_one hq ht
    obtain ⟨A, hA, ha, na⟩ := ih hP
    refine ⟨p ::ₘ A, ?_, Multiset.forall_mem_cons.mpr ⟨⟨hv, by simpa only [Strand.raw, he] using hl⟩,ha⟩,
      by simp only [Multiset.card_cons, na]⟩
    simp only [raws, coloredSum, Multiset.cons_bind, Strand.raw, he] at hA ⊢
    rw [hA]

end EG184.Routing.ShortPaths
