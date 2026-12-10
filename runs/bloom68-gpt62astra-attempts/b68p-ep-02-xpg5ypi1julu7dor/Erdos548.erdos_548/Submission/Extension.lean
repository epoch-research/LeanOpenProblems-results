import Submission.Core

/-! Extend a record by splitting its first free list at the first neighbour of the new parent. -/

namespace Erdos548.Counting

/-- Moving the last mark past the gaps puts it back between the last gap and the free tail. -/
private theorem unsplit_perm {α : Type*} {m k : ℕ} (mark : Fin (m+1) → α)
    (gap : Fin (k+1) → List α) (tail b : List α) :
    (List.ofFn mark ++ (List.ofFn gap).flatten ++ tail ++ b).Perm
      (List.ofFn (Fin.init mark) ++ (List.ofFn (Fin.init gap)).flatten ++
        (gap (Fin.last k) ++ mark (Fin.last m) :: tail) ++ b) := by
  rw [List.ofFn_succ_last (f := mark), List.ofFn_succ_last (f := gap)]
  have move := (List.perm_middle (a := mark (Fin.last m))
    (l₁ := (List.ofFn (Fin.init gap)).flatten ++ gap (Fin.last k)) (l₂ := tail ++ b)).symm
  simpa only [Fin.init_def, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc, List.cons_append, List.nil_append] using
    move.append_left (List.ofFn (Fin.init mark))

variable {s n : ℕ} {P : Shape (s+1)} {G : SimpleGraph (Fin n)}

/-- Read the previous record from a successful extension, without any search. -/
private def unsplit (r : Record P G) : Record (prev P) G where
  mark := Fin.init r.mark
  gap := Fin.init r.gap
  a := r.gap (Fin.last s) ++ r.mark (Fin.last (s+2)) :: r.a
  b := r.b
  initEdge := r.initEdge
  childEdge i := r.childEdge i.castSucc
  avoid i := r.avoid i.castSucc
  covers := (unsplit_perm r.mark r.gap r.a r.b).symm.trans r.covers

private def extendAt (r : Record (prev P) G) (pre : List (Fin n)) (z : Fin n)
    (tail : List (Fin n)) (ha : r.a = pre ++ z :: tail)
    (hp : ∀ w ∈ pre, ¬G.Adj (r.mark (lastPar P)) w) (hz : G.Adj (r.mark (lastPar P)) z) :
    Record P G := by
  let mark := Fin.snoc (α := fun _ => Fin n) r.mark z
  let gap := Fin.snoc (α := fun _ => List (Fin n)) r.gap pre
  have old (i : Fin (s+2)) : mark i.castSucc = r.mark i := Fin.snoc_castSucc ..
  have last : mark (Fin.last (s+2)) = z := Fin.snoc_last ..
  refine { mark := mark, gap := gap, a := tail, b := r.b, initEdge := ?_,
           childEdge := ?_, avoid := ?_, covers := ?_ }
  · change G.Adj (mark (0 : Fin (s+2)).castSucc) (mark (1 : Fin (s+2)).castSucc)
    simpa only [old] using r.initEdge
  · intro i
    cases i using Fin.lastCases with
    | cast i =>
      change G.Adj (mark (par (prev P) i).castSucc) (mark (kid i).castSucc)
      simpa only [old] using r.childEdge i
    | last =>
      change G.Adj (mark (lastPar P).castSucc) (mark (Fin.last (s+2)))
      simpa only [old, last] using hz
  · intro i
    cases i using Fin.lastCases with
    | cast i =>
      change ∀ w ∈ gap i.castSucc, ¬G.Adj (mark (par (prev P) i).castSucc) w
      simpa only [gap, Fin.snoc_castSucc, old] using r.avoid i
    | last =>
      change ∀ w ∈ gap (Fin.last s), ¬G.Adj (mark (lastPar P).castSucc) w
      simpa only [gap, Fin.snoc_last, old] using hp
  · apply (unsplit_perm mark gap tail r.b).trans
    simpa only [mark, gap, Fin.init_snoc, Fin.snoc_last, ha] using r.covers

/-- Either the free list is blocked at the last parent, or its first neighbour becomes the
new leaf. Both outputs retain enough information to reconstruct the input. -/
theorem extension_embedding {s n : ℕ} (P : Shape (s+1)) (G : SimpleGraph (Fin n)) :
    Nonempty (Record (prev P) G ↪ (Failed (prev P) G (lastPar P) ⊕ Record P G)) := by
  classical
  let back : Failed (prev P) G (lastPar P) ⊕ Record P G → Record (prev P) G :=
    Sum.elim Subtype.val unsplit
  let split (r : Record (prev P) G) : {out // back out = r} := by
    let skip (w : Fin n) := decide (¬G.Adj (r.mark (lastPar P)) w)
    let pre := r.a.takeWhile skip
    cases h : r.a.dropWhile skip with
    | nil =>
      refine ⟨.inl ⟨r, ?_⟩, rfl⟩
      simpa [skip] using List.dropWhile_eq_nil_iff.mp h
    | cons z tail =>
      have ha : r.a = pre ++ z :: tail := by
        rw [← h]
        exact List.takeWhile_append_dropWhile.symm
      have hp (w : Fin n) (hw : w ∈ pre) : ¬G.Adj (r.mark (lastPar P)) w :=
        of_decide_eq_true (List.mem_takeWhile_imp (p := skip) hw)
      have hz : G.Adj (r.mark (lastPar P)) z := by
        have hs : skip z = false := by
          simpa only [h, List.head?_cons] using List.head?_dropWhile_not skip r.a
        simpa [skip] using hs
      let r' := extendAt r pre z tail ha hp hz
      refine ⟨.inr r', ?_⟩
      change unsplit r' = r
      apply Record.ext <;> simp only [r', unsplit, extendAt, Fin.init_snoc, Fin.snoc_last, ha]
  exact ⟨⟨fun r => (split r).val, Function.LeftInverse.injective (g := back)
    (fun r => (split r).property)⟩⟩

end Erdos548.Counting
