import Submission.SparseGroupsClasses

/-! # Closing the class pattern of a chunk

In a crossing chunk every edge originally goes from `C` to `D`. Keep
consecutive pairs, reversing the second edge of each pair. The last end
then belongs to `C`, just like the first start. An unpaired final edge is
left out of the payload rather than placed in a misaligned singleton.
-/

namespace EG.Route.SparseGroups

variable {V : Type*}

private theorem rotate_one {α : Type*} (x : α) (xs : List α) :
    (x :: xs).rotateLeft 1 = xs ++ [x] := by
  cases xs with
  | nil => rfl
  | cons y ys => simp [List.rotateLeft]

private theorem aligned_common {P : Finset (Finset V)} {C : Finset V} (hC : C ∈ P)
    (b : Batch V) (h : ∀ p ∈ b, p.a ∈ C ∧ p.z ∈ C) : Aligned (Same P) b := by
  cases b with
  | nil => simp [Aligned]
  | cons first ps =>
    intro pq hm
    obtain ⟨hp, hq⟩ := List.of_mem_zip hm
    rw [rotate_one] at hq
    have hq' : pq.2 ∈ first :: ps := by simpa [or_comm] using hq
    exact ⟨C, hC, (h _ hp).2, (h _ hq').1⟩

/-- Gap condition on a linear list, with the previous end and the final
successor supplied externally. Taking the successor to be the first rod
accounts for the cyclic gap as well. -/
private def Thread (rel : V → V → Prop) (x y : V) : Batch V → Prop
  | [] => rel x y
  | p :: ps => rel x p.a ∧ Thread rel p.z y ps

private theorem thread_zip {rel : V → V → Prop} (first p : Rod V) (ps : Batch V)
    (h : Thread rel p.z first.a ps) :
    ∀ pq ∈ (p :: ps).zip (ps ++ [first]), rel pq.1.z pq.2.a := by
  induction ps generalizing p with
  | nil =>
    intro pq hpq
    obtain rfl := List.mem_singleton.mp hpq
    exact h
  | cons q ps ih =>
    intro pq hpq
    rcases List.mem_cons.mp hpq with rfl | hm
    · exact h.1
    · exact ih q h.2 pq hm

private theorem aligned_cons {rel : V → V → Prop} {p : Rod V} {ps : Batch V}
    (h : Thread rel p.z p.a ps) : Aligned rel (p :: ps) := by
  simpa only [Aligned, rotate_one] using thread_zip p p ps h

private def alternate : Batch V → Batch V
  | [] => []
  | [_] => []
  | p :: q :: ps => p :: q.rev :: alternate ps

private theorem alternate_thread {C D : Finset V} {P : Finset (Finset V)} (hC : C ∈ P) (hD : D ∈ P)
    (b : Batch V) : (∀ p ∈ b, p.a ∈ C ∧ p.z ∈ D) →
    ∀ x ∈ C, ∀ y ∈ C, Thread (Same P) x y (alternate b) := by
  induction b using List.twoStepInduction with
  | nil | singleton _ => exact fun _ x hx y hy => ⟨C, hC, hx, hy⟩
  | cons_cons p q ps ih _ =>
    intro h x hx y hy
    have hp := h p (.head _)
    have hq := h q (.tail _ (.head _))
    exact ⟨⟨C, hC, hx, hp.1⟩, ⟨D, hD, hp.2, hq.2⟩,
      ih (fun r hr => h r (.tail _ (.tail _ hr))) q.a hq.1 y hy⟩

private theorem alternate_aligned {C D : Finset V} {P : Finset (Finset V)} (hC : C ∈ P) (hD : D ∈ P)
    (b : Batch V) (h : ∀ p ∈ b, p.a ∈ C ∧ p.z ∈ D) : Aligned (Same P) (alternate b) := by
  match b with
  | [] | [_] => simp [alternate, Aligned]
  | p :: q :: ps =>
    have hp := h p (.head _)
    have hq := h q (.tail _ (.head _))
    exact aligned_cons (p := p) (ps := q.rev :: alternate ps) ⟨⟨D, hD, hp.2, hq.2⟩,
      alternate_thread hC hD ps (fun r hr => h r (.tail _ (.tail _ hr))) q.a hq.1 p.a hp.1⟩

private theorem alternate_length (b : Batch V) : (alternate b).length ≤ b.length := by
  induction b using List.twoStepInduction with
  | nil | singleton _ => simp [alternate]
  | cons_cons p q ps ih _ => simpa only [alternate, List.length_cons, Nat.add_le_add_iff_right] using ih

/-- Any list-valued resource unchanged up to permutation by reversal can
only lose occurrences in this operation. -/
private theorem alternate_subperm {α : Type*} (f : Rod V → List α) (b : Batch V)
    (h : ∀ p ∈ b, (f p.rev).Perm (f p)) :
    ((alternate b).flatMap f).Subperm (b.flatMap f) := by
  induction b using List.twoStepInduction with
  | nil | singleton _ => exact List.nil_subperm
  | cons_cons p q ps ih _ =>
    exact (List.Subperm.refl (f p)).append ((h q (.tail _ (.head _))).subperm.append
      (ih (fun r hr => h r (.tail _ (.tail _ hr)))))

private theorem reverse_edge {p : Rod V} (hm : p.mid = []) : p.rev.edgeList = p.edgeList := by
  simp [Rod.edgeList, Rod.word, Rod.rev, hm, links, Sym2.eq_swap (a := p.z) (b := p.a)]

private theorem alternate_loss (b : Batch V) (h : ∀ p ∈ b, p.mid = []) :
    (b.flatMap Rod.edgeList).length ≤ ((alternate b).flatMap Rod.edgeList).length + 1 := by
  induction b using List.twoStepInduction with
  | nil => simp [alternate]
  | singleton p => simp [alternate, Rod.edgeList, Rod.word, h p (.head _), links]
  | cons_cons p q ps ih _ =>
    have hrest := ih (fun r hr => h r (.tail _ (.tail _ hr)))
    simp only [alternate, List.flatMap_cons, List.length_append, reverse_edge (h q (.tail _ (.head _)))]
    omega

/-- Occurrence-level certificate for the oriented version of one chunk. -/
structure Oriented (P : Finset (Finset V)) (b c : Batch V) : Prop where
  aligned : Aligned (Same P) c
  length_le : c.length ≤ b.length
  vertices : (c.flatMap Rod.word).Subperm (b.flatMap Rod.word)
  edges : (c.flatMap Rod.edgeList).Subperm (b.flatMap Rod.edgeList)
  ends : (c.flatMap Rod.ends).Subperm (b.flatMap Rod.ends)
  loss : (b.flatMap Rod.edgeList).length ≤ (c.flatMap Rod.edgeList).length + 1

theorem orient_chunk {P : Finset (Finset V)} {b : Batch V} (hb : Pattern P b) :
    ∃ c : Batch V, Oriented P b c := by
  rcases hb with ⟨C, hC, hr⟩ | ⟨C, hC, D, hD, hr⟩
  · exact ⟨b, aligned_common hC b hr, le_rfl, .refl _, .refl _, .refl _, Nat.le_succ _⟩
  · have hs (p) (hp : p ∈ b) := (hr p hp).2.2
    refine ⟨alternate b, alternate_aligned hC hD b (fun p hp => ⟨(hr p hp).1, (hr p hp).2.1⟩),
      alternate_length b, alternate_subperm _ b ?_, alternate_subperm _ b ?_,
      alternate_subperm _ b ?_, alternate_loss b hs⟩
    · intro p hp
      simpa only [Rod.rev, Rod.word, hs p hp, List.reverse_nil, List.nil_append] using List.Perm.swap p.a p.z []
    · intro p hp; rw [reverse_edge (hs p hp)]
    · intro p _; exact List.Perm.swap p.a p.z []

end EG.Route.SparseGroups
