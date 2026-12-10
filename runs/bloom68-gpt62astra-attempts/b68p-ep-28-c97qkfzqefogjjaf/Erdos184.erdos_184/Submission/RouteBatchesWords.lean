import Submission.RouterAPI

/-! # The cyclic schedule of a batch and splicing its vertex words -/

namespace EG.Route.Closing
variable {V : Type*}

/-- Schedule for a suffix: each rod goes to its successor, with `first` as
successor when there are no more rods. -/
def gaps (first : Rod V) : Batch V → List (Rod V × Rod V)
  | [] => []
  | p :: ps => (p, ps.headD first) :: gaps first ps

/-- Endpoint occurrences still to be charged to the oracle requests. -/
def charges (first : Rod V) (b : Batch V) : List V :=
  (gaps first b).flatMap fun pq => [pq.1.z, pq.2.a]

theorem charges_cons (first p : Rod V) (ps : Batch V) :
    charges first (p :: ps) = [p.z, (ps.headD first).a] ++ charges first ps := rfl

private theorem head_charges (first : Rod V) (b : Batch V) :
    (b.headD first).a :: charges first b = (b.flatMap Rod.ends) ++ [first.a] := by
  induction b with
  | nil => rfl
  | cons p ps ih => exact congrArg (p.a :: p.z :: ·) ih

/-- Closing the schedule rotates the terminal list; in particular the exact
multiplicity available for every vertex is unchanged. -/
theorem count_charges [DecidableEq V] (first : Rod V) (ps : Batch V) (v : V) :
    (charges first (first :: ps)).count v = ((first :: ps).flatMap Rod.ends).count v := by
  have h := congrArg (List.count v) (head_charges first (first :: ps))
  simp only [List.headD_cons, List.count_cons, List.count_append, List.count_nil, Nat.zero_add] at h
  omega

private theorem gaps_eq_zip (first p : Rod V) (ps : Batch V) :
    gaps first (p :: ps) = (p :: ps).zip (ps ++ [first]) := by
  induction ps generalizing p with
  | nil => rfl
  | cons q ps ih => exact congrArg ((p,q) :: ·) (ih q)

private theorem rotateLeft_cons_one {α : Type*} (x : α) (xs : List α) :
    (x :: xs).rotateLeft 1 = xs ++ [x] := by
  cases xs with
  | nil => rfl
  | cons y ys => simp [List.rotateLeft]

private theorem ends_distinct (b : Batch V) (hn : (b.flatMap Rod.word).Nodup) :
    ∀ p ∈ b, ∀ q ∈ b, p.z ≠ q.a := by
  induction b with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨hr, hrs, hdis⟩ := List.nodup_append'.mp hn
    have ha (p : Rod V) : p.a ∈ p.word := .head _
    have hz (p : Rod V) : p.z ∈ p.word := by simp [Rod.word]
    intro p hp q hq
    rcases List.mem_cons.mp hp with rfl | hp <;> rcases List.mem_cons.mp hq with hq | hq
    · subst q
      exact fun he => (List.nodup_cons.mp hr).1 (by simp [← he])
    · intro he
      exact hdis (hz p) (he ▸ List.mem_flatMap.mpr ⟨q, hq, ha q⟩)
    · subst q
      intro he
      exact hdis (ha r) (he ▸ List.mem_flatMap.mpr ⟨p, hp, hz p⟩)
    · exact ih hrs _ hp _ hq

/-- The schedule can request distinct, supported endpoints even when a batch
is a singleton (in that case simplicity of the rod is essential). -/
theorem gaps_ready {W : Finset V} {rel : V → V → Prop} {first : Rod V} {ps : Batch V}
    (hn : ((first :: ps).flatMap Rod.word).Nodup)
    (hs : ∀ p ∈ first :: ps, ∀ v ∈ p.word, v ∈ W) (hal : Aligned rel (first :: ps)) :
    ∀ pq ∈ gaps first (first :: ps), pq.1.z ∈ W ∧ pq.2.a ∈ W ∧ pq.1.z ≠ pq.2.a ∧ rel pq.1.z pq.2.a := by
  intro ⟨p,q⟩ hm
  rw [gaps_eq_zip] at hm
  obtain ⟨hp, hq⟩ := List.of_mem_zip hm
  have hq' : q ∈ first :: ps := by simpa [or_comm] using hq
  exact ⟨hs p hp _ (by simp [Rod.word]), hs q hq' _ (.head _), ends_distinct _ hn p hp q hq',
    hal (p,q) (by rwa [rotateLeft_cons_one])⟩

private theorem links_splice (x : List V) (c : V) (y : List V) :
    links (x ++ c :: y) = links (x ++ [c]) ++ links (c :: y) := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    cases x with
    | nil => rfl
    | cons a' x => exact congrArg (s(a,a') :: ·) ih

/-- One payload, its outgoing link, and the continuation meet at their
endpoints; those vertices are not duplicated in the assembled word. -/
theorem links_block (p : Rod V) (s : List V) (c : V) (l : List V) :
    links (p.word ++ (s ++ c :: l)) =
      p.edgeList ++ (links (p.z :: (s ++ [c])) ++ links (c :: l)) := by
  have cut := links_splice (p.a :: p.mid) p.z (s ++ c :: l)
  have cut' : links (p.z :: (s ++ c :: l)) = links (p.z :: (s ++ [c])) ++ links (c :: l) :=
    links_splice (p.z :: s) c l
  rw [cut'] at cut
  simpa only [Rod.word, Rod.edgeList, List.cons_append, List.append_assoc, List.nil_append] using cut

end EG.Route.Closing
