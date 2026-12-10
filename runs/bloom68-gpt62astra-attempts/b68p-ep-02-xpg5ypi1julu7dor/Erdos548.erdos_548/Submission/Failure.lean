import Submission.Core

/-! Encoding a failed record in the order specified by a rerooted reading. -/

namespace Erdos548.Counting

open scoped List

variable {s n : ℕ} {P : Shape s} {G : SimpleGraph (Fin n)} {q : Fin (s+2)}

/-- The last slot is the failed free list, tested at the new root. -/
private def slots (r : Record P G) : Fin (s+1) → List (Fin n) :=
  Fin.snoc (α := fun _ => List (Fin n)) r.gap r.a

variable (R : Reading P q)

private def markAt (r : Record P G) (j : Fin (s+2)) := r.mark (R.node j)

private def gapAt (r : Record P G) (i : Fin (s+1)) := slots r (R.slot i)

private def block (r : Record P G) (i : Fin (s+1)) := gapAt R r i ++ [markAt R r i.succ]

/-- The unread word after the root and the first `k` blocks. -/
private def suffix (r : Record P G) (k : ℕ) : List (Fin n) :=
  ((List.finRange (s+1)).drop k).flatMap (block R r) ++ r.b

private def wordList (r : Record P G) := markAt R r 0 :: suffix R r 0

private theorem wordList_perm (r : Record P G) : (wordList R r).Perm (List.finRange n) := by
  -- Unshuffle the blocks into the child marks and the avoidance lists.
  have blocks : ((List.finRange (s+1)).flatMap (block R r)).Perm
      (List.ofFn (fun i => markAt R r i.succ) ++ (List.ofFn (gapAt R r)).flatten) := by
    have h := (List.flatMap_append_perm (List.finRange (s+1)) (gapAt R r)
      (fun i => [markAt R r i.succ])).symm.trans List.perm_append_comm
    rw [← List.map_eq_flatMap (f := fun i : Fin (s+1) => markAt R r i.succ)] at h
    rw [List.ofFn_eq_map (f := fun i => markAt R r i.succ), List.ofFn_eq_map (f := gapAt R r)]
    exact h
  have gaps : (List.ofFn (gapAt R r)).flatten.Perm ((List.ofFn r.gap).flatten ++ r.a) := by
    apply (R.slot.ofFn_comp_perm (slots r)).flatten.trans
    rw [List.ofFn_succ_last (f := slots r)]
    simp only [slots, Fin.snoc_castSucc, Fin.snoc_last, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.Perm.refl]
  calc
    (wordList R r).Perm ((List.ofFn (markAt R r) ++ (List.ofFn (gapAt R r)).flatten) ++ r.b) := by
      simpa only [wordList, suffix, List.drop_zero, List.ofFn_succ (f := markAt R r),
        List.cons_append] using (blocks.cons (markAt R r 0)).append_right r.b
    _ ~ ((List.ofFn r.mark ++ ((List.ofFn r.gap).flatten ++ r.a)) ++ r.b) :=
      ((R.node.ofFn_comp_perm r.mark).append gaps).append_right r.b
    _ ~ List.finRange n := by simpa only [List.append_assoc] using r.covers

private theorem suffix_step (r : Record P G) (i : Fin (s+1)) :
    suffix R r i.val = gapAt R r i ++ markAt R r i.succ :: suffix R r (i.val+1) := by
  have h : i.val < (List.finRange (s+1)).length := by simpa using i.isLt
  rw [suffix, List.drop_eq_getElem_cons h]
  simp only [List.flatMap_cons, List.getElem_finRange, Fin.cast_mk, block, suffix, List.append_assoc,
    List.cons_append, List.nil_append]

private theorem suffix_end (r : Record P G) : suffix R r (s+1) = r.b := by
  have h : (List.finRange (s+1)).drop (s+1) = [] := List.drop_of_length_le (by simp)
  simp [suffix, h]

/-- Find the first admissible letter, returning its prefix, the letter and its suffix.
This is the single-step parser from `Decoder.lean`. -/
private def splitAtGood {α : Type*} (ok : α → Bool) : List α → Option (List α × α × List α)
  | [] => none
  | a :: rest => if ok a then some ([], a, rest) else do
      let (g, z, t) ← splitAtGood ok rest
      pure (a :: g, z, t)

private theorem splitAtGood_delimited {α : Type*} (ok : α → Bool) (g : List α) (z : α) (t : List α)
    (hg : ∀ a ∈ g, ok a = false) (hz : ok z = true) :
    splitAtGood ok (g ++ z :: t) = some (g, z, t) := by
  induction g with
  | nil => simp [splitAtGood, hz]
  | cons a g ih =>
    have ha := hg a (by simp)
    have htail : ∀ b ∈ g, ok b = false := fun b hb => hg b (by simp [hb])
    simp [splitAtGood, ha, ih htail]

private def slotParent (P : Shape s) (q : Fin (s+2)) :=
  Fin.snoc (α := fun _ => Fin (s+2)) (par P) q

private theorem slot_avoid (r : Failed P G q) (j : Fin (s+1)) :
    ∀ w ∈ slots r.val j, ¬G.Adj (r.val.mark (slotParent P q j)) w := by
  cases j using Fin.lastCases with
  | last => simpa only [slots, slotParent, Fin.snoc_last] using r.property
  | cast i => simpa only [slots, slotParent, Fin.snoc_castSucc] using r.val.avoid i

private theorem parse_step [DecidableRel G.Adj] (r : Failed P G q) (i : Fin (s+1)) :
    splitAtGood (fun w => decide (G.Adj (r.val.mark (slotParent P q (R.slot i))) w))
      (suffix R r.val i.val) = some (gapAt R r.val i, markAt R r.val i.succ,
        suffix R r.val (i.val+1)) := by
  rw [suffix_step R r.val i]
  apply splitAtGood_delimited
  · intro w hw
    exact decide_eq_false (slot_avoid r (R.slot i) w hw)
  · exact decide_eq_true (r.val.map_link (R.link i))

/-- Equal words agree on all marks and slots already read, and leave equal unread suffixes. -/
private theorem recover_prefix {r t : Failed P G q} (e : wordList R r.val = wordList R t.val)
    (k : ℕ) (hk : k ≤ s+1) :
    (∀ j : Fin (s+2), j.val ≤ k → markAt R r.val j = markAt R t.val j) ∧
    (∀ i : Fin (s+1), i.val < k → gapAt R r.val i = gapAt R t.val i) ∧
    suffix R r.val k = suffix R t.val k := by
  classical
  induction k with
  | zero =>
    obtain ⟨hroot, hrest⟩ := List.cons.inj e
    refine ⟨?_, fun i hi => by omega, hrest⟩
    intro j hj
    have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
    simpa only [hj0] using hroot
  | succ k ih =>
    let i : Fin (s+1) := ⟨k, by omega⟩
    obtain ⟨hm, hg, he⟩ := ih (by omega)
    -- The schedule locates the current parent among the marks already known to agree.
    have hp : r.val.mark (slotParent P q (R.slot i)) = t.val.mark (slotParent P q (R.slot i)) := by
      have prior := hm (R.node.symm (slotParent P q (R.slot i))) (Nat.le_of_lt_succ (R.before i))
      simpa only [markAt, Equiv.apply_symm_apply] using prior
    have h := parse_step R r i
    rw [hp, he, parse_step R t i] at h
    obtain ⟨hgap, hchild, hrest⟩ : gapAt R r.val i = gapAt R t.val i ∧
        markAt R r.val i.succ = markAt R t.val i.succ ∧
        suffix R r.val (k+1) = suffix R t.val (k+1) := by
      simpa only [Option.some.injEq, Prod.mk.injEq] using h.symm
    refine ⟨?_, ?_, hrest⟩
    · intro j hj
      by_cases hle : j.val ≤ k
      · exact hm j hle
      · have hj' : j = i.succ := Fin.ext (by change j.val = k+1; omega)
        simpa only [hj'] using hchild
    · intro j hj
      by_cases hlt : j.val < k
      · exact hg j hlt
      · have hj' : j = i := Fin.ext (by change j.val = k; omega)
        simpa only [hj'] using hgap

/-- Charge each failed record to its word in the rerooted reading order. -/
theorem failure_embedding {s n : ℕ} (P : Shape s) (G : SimpleGraph (Fin n)) (q : Fin (s+2))
    (R : Reading P q) : Nonempty (Failed P G q ↪ Word n) := by
  refine ⟨⟨fun r => ⟨wordList R r.val, wordList_perm R r.val⟩, ?_⟩⟩
  intro r t e
  obtain ⟨hm, hg, hb⟩ := recover_prefix R (r := r) (t := t) (congrArg Subtype.val e) (s+1) le_rfl
  have hslots (j : Fin (s+1)) : slots r.val j = slots t.val j := by
    simpa only [gapAt, Equiv.apply_symm_apply] using hg (R.slot.symm j) (R.slot.symm j).isLt
  apply Subtype.ext
  apply Record.ext
  · funext j
    simpa only [markAt, Equiv.apply_symm_apply] using
      hm (R.node.symm j) (Nat.le_of_lt_succ (R.node.symm j).isLt)
  · funext i
    simpa only [slots, Fin.snoc_castSucc] using hslots i.castSucc
  · simpa only [slots, Fin.snoc_last] using hslots (Fin.last s)
  · simpa only [suffix_end] using hb

end Erdos548.Counting
