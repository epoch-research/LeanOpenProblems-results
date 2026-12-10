import Submission.Basic

/-! # Writing the orbits of a fixed-point-free permutation as lists -/

namespace EG.Tours

variable {I : Type*} [Fintype I]

private theorem orbit_rotate [DecidableEq I] (p : Equiv.Perm I) (x : I) :
    (p.toList x).rotate 1 = (p.toList x).map p := by
  have iter (n : ℕ) (d : I) : List.iterate p (p d) n = (List.iterate p d n).map p := by
    induction n generalizing d with
    | zero => rfl
    | succ n ih => exact congrArg (List.cons (p d)) (ih (p d))
  rw [← p.toList_pow_apply_eq_rotate x 1, pow_one]
  simp only [Equiv.Perm.toList, Equiv.Perm.cycleOf_self_apply, iter]

/-- A list for each orbit; taken together, the lists use each index exactly
once. One-place rotation on every list is application of the permutation. -/
theorem cycle_lists (p : Equiv.Perm I) (hn : ∀ i, p i ≠ i) :
    ∃ C : List (List I), C.flatten.Perm (Finset.univ : Finset I).toList ∧
      ∀ l ∈ C, l ≠ [] ∧ l.rotate 1 = l.map p := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid p)
  let label : I → Q := Quotient.mk _
  let L (u : Q) := p.toList u.out
  let qs := (Finset.univ : Finset Q).toList
  have hs (i : I) : i ∈ p.support := Equiv.Perm.mem_support.mpr (hn i)
  have hm (i : I) (u : Q) : i ∈ L u ↔ label i = u := by
    rw [show i ∈ L u ↔ _ from p.mem_toList_iff, and_iff_left (hs u.out)]
    constructor
    · intro h
      exact (Quotient.sound h : label u.out = label i).symm.trans u.out_eq
    · intro h
      exact Quotient.exact (u.out_eq.trans h.symm : label u.out = label i)
  have nd (u : Q) : (L u).Nodup := p.nodup_toList u.out
  have counts (s : List Q) (i : I) : (s.flatMap L).count i = s.count (label i) := by
    induction s with
    | nil => rfl
    | cons u s ih =>
      rw [List.flatMap_cons, List.count_append, ih, (nd u).count]
      by_cases h : label i = u
      · rw [if_pos ((hm i u).2 h), h, List.count_cons_self, Nat.add_comm]
      · rw [if_neg (mt (hm i u).1 h), List.count_cons_of_ne (Ne.symm h), Nat.zero_add]
  refine ⟨qs.map L, ?_, ?_⟩
  · apply List.perm_iff_count.mpr
    intro i
    rw [← List.flatMap_def, counts, (Finset.nodup_toList _).count, (Finset.nodup_toList _).count]
    simp
  · intro l hl
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hl
    exact ⟨fun h => Equiv.Perm.toList_eq_nil_iff.mp h (hs u.out), orbit_rotate p u.out⟩

end EG.Tours
