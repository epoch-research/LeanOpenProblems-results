import Submission.ScannerCount

/-!
# Moves of the tree scanner

The left list is in scan order. Descent keeps the skipped labels in word
order; advancement records the consumed block in scan order instead.
-/

namespace TreeScanner

open ScannerCount

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Descend to the chosen neighbor and reserve the old root as its marker. -/
@[simps] def down (s : State G) (skip : List V) (w : V) (tail : List V)
    (hl : s.left = skip ++ w :: tail) (ha : G.Adj s.root w) : State G := by
  have perm : (w :: (tail.reverse ++ s.root :: (skip.reverse ++ s.mark :: s.right))).Perm
      (s.root :: s.word) := by
    simp only [State.word, hl, List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    exact List.cons_append_cons_perm
  exact {
    root := w, left := tail, mark := s.root, right := skip.reverse ++ s.mark :: s.right
    adj := ha.symm
    nodup := perm.nodup_iff.mpr s.nodup
    length_eq := perm.length_eq.trans s.length_eq }

/-- A successful first choice can be undone: on the new right, the old marker
is the first neighbor of the old root, immediately after the reversed skip. -/
theorem down_inj {s t : State G} {p q : List V} {w z : V} {a b : List V}
    (hs : s.left = p ++ w :: a) (ht : t.left = q ++ z :: b)
    (hw : G.Adj s.root w) (hz : G.Adj t.root z)
    (hp : ∀ x ∈ p, ¬ G.Adj s.root x) (hq : ∀ x ∈ q, ¬ G.Adj t.root x)
    (h : down s p w a hs hw = down t q z b ht hz) : s = t := by
  classical
  let pass (u x : V) := decide (¬ G.Adj u x)
  have recover (r : State G) (k : List V) (hk : ∀ x ∈ k, ¬ G.Adj r.root x) :
      (k.reverse ++ r.mark :: r.right).takeWhile (pass r.root) = k.reverse := by
    rw [List.takeWhile_append_of_pos (p := pass r.root) (by simpa [pass] using hk)]
    simp [List.takeWhile, pass, r.adj]
  have hpq := congrArg (fun d : State G => d.right.takeWhile (pass d.mark)) h
  simp only [down_right, down_mark, recover s p hp, recover t q hq, List.reverse_inj] at hpq
  subst q
  have right : p.reverse ++ s.mark :: s.right = p.reverse ++ t.mark :: t.right :=
    congrArg State.right h
  obtain ⟨hm, hr⟩ := List.cons.inj (List.append_cancel_left right)
  have hwz : w = z := congrArg State.root h
  have hab : a = b := congrArg State.left h
  exact State.ext (congrArg State.mark h) (by rw [hs, ht, hwz, hab]) hm hr

/-- Consume a block at the current root, recording it on the right in scan order. -/
@[simps] def advance (s : State G) (c tail : List V) (hl : s.left = c ++ tail) : State G := by
  have perm : (s.root :: (tail.reverse ++ s.mark :: (c ++ s.right))).Perm (s.root :: s.word) := by
    simp only [State.word, hl, List.reverse_append, List.append_assoc]
    apply List.Perm.cons
    apply List.Perm.append_left
    exact List.perm_middle.symm.trans ((List.reverse_perm c).symm.append_right _)
  exact {
    root := s.root, left := tail, mark := s.mark, right := c ++ s.right
    adj := s.adj
    nodup := perm.nodup_iff.mpr s.nodup
    length_eq := perm.length_eq.trans s.length_eq }

/-- The root and any consumed prefix are distinct labels, none of them the marker. -/
theorem nodup_region (s : State G) {c tail : List V} (hl : s.left = c ++ tail) :
    (s.root :: c).Nodup ∧ s.mark ∉ s.root :: c := by
  have perm := ((List.reverse_perm s.left).append_right (s.mark :: s.right)).cons s.root
  have cut : ((s.root :: c) ++ (tail ++ s.mark :: s.right)).Nodup := by
    simpa only [hl, List.cons_append, List.append_assoc] using perm.nodup_iff.mp s.nodup
  obtain ⟨hc, _, hd⟩ := List.nodup_append'.mp cut
  exact ⟨hc, fun h => hd h List.mem_append_cons_self⟩

end TreeScanner
