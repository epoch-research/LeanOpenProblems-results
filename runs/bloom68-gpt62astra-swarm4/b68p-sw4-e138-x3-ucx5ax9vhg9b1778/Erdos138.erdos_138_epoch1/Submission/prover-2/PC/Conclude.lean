import Submission.PC.Schedule
import Submission.PC.Physical
import Submission.PC.Dictionary
import Submission.PC.RadixRow
import Submission.PC.SampleRows

/-! # Pulling the sampled row coloring back to the integer interval -/

namespace PC
open Schedule

/-- At the scheduled progression lengths, one coloring avoids every monochromatic
progression in the entire target interval. -/
theorem schedule_avoid (A : ℕ) (hA : 0 < A) :
    ∀ᶠ n : ℕ in Filter.atTop, Avoid (n^16) (2^(A*(n^16))) := by
  classical
  filter_upwards [Schedule.eventually_valid A hA] with n h
  change Avoid (k n) (2^(A * k n))
  rw [← h.N_eq]
  let E := Physical (k n) (N A n)
  let label := readLabel (B A n) (R n) (t n)
  let norm := readNorm (B A n) (t n)
  let lo (e : E) (j : Fin (k n)) := label (physTerm e j)
  let val (e : E) (j : Fin (k n)) := norm (physTerm e j)
  have hB : 0 < B A n := (by decide : 0 < 2).trans_le h.B_ge
  have hR : 0 < R n := Nat.zero_lt_succ _
  have label_val (x : ℕ) : (label x).val = hash (B A n) (R n) (t n) x :=
    min_eq_left (hash_le hB hR _ _)
  have rows (e : E) : ∃ m : Fin (K A n + 1), 0 < m.val ∧ IsRow (lo e) (val e) m.val := by
    refine radix_isRow (a := e.val.1.val) (d := e.val.2.val) rfl h.R_lt hB h.t_pos
      e.property.1 e.property.2 (lo e) (val e) ?_ ?_
    · intro x y
      simp only [Fin.ext_iff, lo, label_val, physTerm]
    · intro j
      exact min_eq_left (energy_le hB _ _)
  choose M hM hrow using rows
  obtain ⟨D, hDcard, hDpos, hD⟩ := physical_dictionary hB hR
    ((by decide : 0 < 2).trans_le h.k_ge) M hM
  obtain ⟨q, hq, hr⟩ := choosePrivate D (privatePool n) h.pool_nonempty (bDiv n) (r n)
    (fun u hu => h.divisors _ (hDpos u hu) (Nat.le_of_lt_succ u.2.isLt))
    ((Nat.mul_le_mul_right _ hDcard).trans_lt h.key_budget)
  obtain ⟨T, hTcard, hT⟩ := repair_dictionary D q hr
  have hcard := physCard (k n) (N A n)
  obtain ⟨F, hF⟩ := sampleRows (L := L n) (s := s A n) (bV := bV A) (bW := bW A)
    (capV := capV n) (capW := capW A n) lo val M q D T hM hrow
    (fun x => (mem_privatePool.mp (hq x)).1) (fun x => (mem_privatePool.mp (hq x)).2.1)
    hD (fun e => hT (lo e, M e) (hD e) (val e) (hrow e))
    h.L_pos h.L_le h.bV_ge h.bW_ge le_rfl (fun x => h.local_budget _ (hq x))
    ((Nat.mul_le_mul_left 2 hDcard).trans_lt h.U_budget)
    ((Nat.mul_le_mul_right _ hcard).trans_lt h.V_budget)
    ((Nat.mul_le_mul_right _ hcard).trans_lt h.W_budget)
    ((Nat.mul_le_mul_left 4 (hTcard.trans (Nat.mul_le_mul_right _ hDcard))).trans_lt h.repair_budget)
    h.short_edits h.long_edits
  refine avoid_of_physical h.k_ge (fun x => F (label x) (norm x)) ?_
  intro e shade
  obtain ⟨j, hj⟩ := hF e (!shade)
  exact ⟨j, fun he => shade.not_ne_self (hj.symm.trans he)⟩

end PC
