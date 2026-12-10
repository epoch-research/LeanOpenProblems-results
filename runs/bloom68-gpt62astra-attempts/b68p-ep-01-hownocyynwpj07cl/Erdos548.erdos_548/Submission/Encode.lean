import Submission.WordDefs

/-! Permutation preservation and unique greedy parsing of the re-ordered word. -/

namespace Erdos548.Words

variable {V : Type*}

/-- Move the last letter of each gap/letter block to the list of accepted letters. -/
private theorem blocks_perm {n : ℕ} (z : Fin n → V) (a : Fin n → List V) :
    (List.ofFn (fun i ↦ a i ++ [z i])).flatten.Perm
      (List.ofFn z ++ (List.ofFn a).flatten) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.flatten_cons, List.append_assoc, List.cons_append]
    exact List.perm_middle.trans <| (((ih (fun i ↦ z i.succ) (fun i ↦ a i.succ)).append_left
      (a 0)).trans (List.perm_append_comm_assoc _ _ _)).cons _

private theorem pack_perm {n : ℕ} (x : Fin (n + 1) → V) (a : Fin n → List V) (rest : List V) :
    (pack x a rest).Perm ((List.ofFn x ++ (List.ofFn a).flatten) ++ rest) := by
  rw [pack, List.ofFn_succ (f := x)]
  exact ((blocks_perm (fun i ↦ x i.succ) a).append_right rest).cons _

/-- Encoding just permutes the letters, including those inside the moved gaps. -/
theorem encode_perm {s : ℕ} {p : ℕ → ℕ} {G : SimpleGraph V} (h : Reorder s p)
    (c : Charge G p s) : (encode h c).Perm (pack c.x c.a c.rest) := by
  exact (pack_perm (c.x ∘ h.vert) (c.a ∘ h.gap) c.rest).trans <|
    (((h.vert.ofFn_comp_perm c.x).append (h.gap.ofFn_comp_perm c.a).flatten).append_right
      c.rest).trans (pack_perm c.x c.a c.rest).symm

/-- Two splits at the first letter satisfying `P` give identical gaps, hits, and tails. -/
private theorem first_hit_unique {P : V → Prop} {a b r t : List V} {x y : V}
    (ma : ∀ v ∈ a, ¬ P v) (hx : P x) (mb : ∀ v ∈ b, ¬ P v) (hy : P y)
    (hw : a ++ x :: r = b ++ y :: t) : a = b ∧ x = y ∧ r = t := by
  classical
  have gap {l tail : List V} {z : V} (hm : ∀ v ∈ l, ¬ P v) (hz : P z) :
      (l ++ z :: tail).takeWhile (fun v ↦ decide (¬ P v)) = l := by
    rw [List.takeWhile_append_of_pos (l₁ := l) (by simpa using hm)]
    simp [hz]
  have e := congrArg (List.takeWhile (fun v ↦ decide (¬ P v))) hw
  rw [gap ma hx, gap mb hy] at e
  subst b
  exact ⟨rfl, List.cons.inj (List.append_cancel_left hw)⟩

variable {s : ℕ} {p : ℕ → ℕ} {G : SimpleGraph V}

/-- After the root and `k` requests, only the remaining blocks and the suffix are unread. -/
private def unread (h : Reorder s p) (c : Charge G p s) (k : ℕ) : List V :=
  ((List.ofFn (fun i ↦ c.a (h.gap i) ++ [c.x (h.vert i.succ)])).drop k).flatten ++ c.rest

private theorem unread_step (h : Reorder s p) (c : Charge G p s) (i : Fin (s + 1)) :
    unread h c i.val = c.a (h.gap i) ++ c.x (h.vert i.succ) :: unread h c (i.val + 1) := by
  unfold unread
  rw [List.drop_eq_getElem_cons (i := i.val)]
  · simp only [List.length_ofFn, i.isLt, List.getElem_ofFn, List.flatten_cons, List.append_assoc,
      List.cons_append, List.nil_append]
  · simpa only [List.length_ofFn] using i.isLt

private theorem unread_end (h : Reorder s p) (c : Charge G p s) :
    unread h c (s + 1) = c.rest := by
  unfold unread
  rw [List.drop_of_length_le] <;> simp

/-- After `k` requests the two parses have the same letters so far, the same gaps so far,
and the same unconsumed word. The next requested parent is among those letters. -/
private theorem parse_eq (h : Reorder s p) {c d : Charge G p s} (hw : encode h c = encode h d)
    (k : Fin (s + 2)) :
    (∀ b : Fin (s + 2), b.val ≤ k.val → c.x (h.vert b) = d.x (h.vert b)) ∧
    (∀ i : Fin (s + 1), i.val < k.val → c.a (h.gap i) = d.a (h.gap i)) ∧
    unread h c k.val = unread h d k.val := by
  induction k using Fin.induction with
  | zero =>
    have e : c.x (h.vert 0) = d.x (h.vert 0) ∧ unread h c 0 = unread h d 0 := by
      simpa only [encode, pack, Function.comp_apply, unread, List.drop_zero, List.cons.injEq]
        using hw
    refine ⟨?_, ?_, e.2⟩
    · intro b hb
      simpa only [show b = 0 from Fin.ext (Nat.eq_zero_of_le_zero hb)] using e.1
    · intro i hi
      exact (Nat.not_lt_zero _ hi).elim
  | succ i ih =>
    obtain ⟨hx, ha, hr⟩ := ih
    have hp := hx (h.par i) (h.prev i)
    have miss (q : Charge G p s) : ∀ v ∈ q.a (h.gap i), ¬ G.Adj (q.x (h.vert (h.par i))) v :=
      q.miss _ _ (h.same i)
    have hit (q : Charge G p s) : G.Adj (q.x (h.vert (h.par i))) (q.x (h.vert i.succ)) :=
      q.good _ _ (h.edge i)
    rw [Fin.val_castSucc, unread_step h c i, unread_step h d i] at hr
    obtain ⟨ha', hx', hr'⟩ := first_hit_unique (P := G.Adj (c.x (h.vert (h.par i))))
      (miss c) (hit c) (by rw [hp]; exact miss d) (by rw [hp]; exact hit d) hr
    refine ⟨?_, ?_, hr'⟩
    · intro b hb
      rcases Nat.lt_or_eq_of_le hb with hb | hb
      · exact hx b (Nat.le_of_lt_succ hb)
      · simpa only [show b = i.succ from Fin.ext hb] using hx'
    · intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | hj
      · exact ha j hj
      · simpa only [show j = i from Fin.ext hj] using ha'

/-- The greedy parse determines all data, even when the word has repeated letters. -/
theorem encode_injective (h : Reorder s p) : Function.Injective (encode (G := G) h) := by
  intro c d hw
  obtain ⟨hx, ha, hr⟩ := parse_eq h hw (Fin.last (s + 1))
  have ex : c.x = d.x :=
    h.vert.surjective.injective_comp_right (funext fun j ↦ hx j (Fin.le_last j))
  have ea : c.a = d.a :=
    h.gap.surjective.injective_comp_right (funext fun j ↦ ha j j.isLt)
  have er : c.rest = d.rest := by simpa only [Fin.val_last, unread_end] using hr
  cases c; cases d; congr

end Erdos548.Words
