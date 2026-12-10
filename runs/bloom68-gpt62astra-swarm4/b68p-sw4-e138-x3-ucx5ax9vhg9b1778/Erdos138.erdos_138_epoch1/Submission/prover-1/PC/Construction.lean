import Submission.PC.Schedule
import Submission.PC.Physical
import Submission.PC.RadixRow
import Submission.PC.Dictionary
import Submission.PC.SampleRows

/-! # The private-curvature coloring of the integer interval
Each physical progression provides one row of the sampling problem. Different
progressions can have the same low word: only the smaller dictionary of actual
low-word/curvature pairs is charged for the fair label and private prime choices.
The resulting coloring is a function of the two addresses of a single integer,
independent of any test progression. -/
namespace PC
open Filter Finset Schedule

/-- At every valid scale, one binary coloring avoids all the tested ordinary APs. -/
theorem avoid_of_schedule {A n : ℕ} (h : Valid A n) : Avoid (k n) (N A n) := by
  classical
  let E := Physical (k n) (N A n)
  let H := Fin (labelSize (B A n) (R n) (t n))
  let lo (e : E) (j : Fin (k n)) : H := readLabel (B A n) (R n) (t n) (physTerm e j)
  let v (e : E) (j : Fin (k n)) : Fin (K A n+1) := readNorm (B A n) (t n) (physTerm e j)
  have hB : 0 < B A n := (by decide : 0 < 2).trans_le h.B_ge
  have hR : 0 < R n := Nat.succ_pos _
  have hrows (e : E) : ∃ M : Fin (K A n+1), 0 < M.val ∧ IsRow (lo e) (v e) M.val := by
    apply radix_isRow (a := e.val.1.val) (d := e.val.2.val) rfl h.R_lt hB h.t_pos e.property.1 e.property.2
    · intro x y
      simp only [lo,readLabel,min_eq_left (hash_le hB hR _ _),physTerm]
      exact Fin.ext_iff
    · intro x
      exact min_eq_left (energy_le hB _ _)
  choose M hM hrow using hrows
  obtain ⟨D,hDcard,hDpos,hD⟩ := physical_dictionary hB hR ((by decide : 0 < 2).trans_le h.k_ge) M hM
  have hdiv (e) (he : e ∈ D) := h.divisors e.2.val (hDpos e he) (Nat.le_of_lt_succ e.2.isLt)
  obtain ⟨q,hqmem,hbad⟩ := choosePrivate D (privatePool n) h.pool_nonempty (bDiv n) (r n) hdiv
    ((Nat.mul_le_mul_right _ hDcard).trans_lt h.key_budget)
  obtain ⟨T,hTcard,hT⟩ := repair_dictionary D q hbad
  have hcount := physCard (k n) (N A n)
  obtain ⟨f,hf⟩ := sampleRows (bV := bV A) (bW := bW A) (s := s A n) (capV := capV n)
    (capW := capW A n) lo v M q D T hM hrow (fun h => (mem_privatePool.mp (hqmem h)).1)
    (fun h => (mem_privatePool.mp (hqmem h)).2.1) hD
    (fun e => hT (lo e,M e) (hD e) (v e) (hrow e)) h.L_pos h.L_le h.bV_ge h.bW_ge le_rfl
    (fun H => h.local_budget _ (hqmem H)) ((Nat.mul_le_mul_left 2 hDcard).trans_lt h.U_budget)
    ((Nat.mul_le_mul_right _ hcount).trans_lt h.V_budget) ((Nat.mul_le_mul_right _ hcount).trans_lt h.W_budget)
    ((Nat.mul_le_mul_left 4 (hTcard.trans (Nat.mul_le_mul_right _ hDcard))).trans_lt h.repair_budget)
    h.short_edits h.long_edits
  apply avoid_of_physical h.k_ge (fun x => f (readLabel (B A n) (R n) (t n) x) (readNorm (B A n) (t n) x))
  intro e shade
  obtain ⟨j,hj⟩ := hf e (!shade)
  refine ⟨j,?_⟩
  change f (lo e j) (v e j) ≠ shade
  rw [hj]
  cases shade <;> decide

/-- The ordinary exponential interval lower bound, for each prescribed exponent. -/
theorem avoid_at_powers (A : ℕ) (hA : 0 < A) : ∀ᶠ n : ℕ in atTop, Avoid (n^16) (2^(A*(n^16))) := by
  filter_upwards [eventually_valid A hA] with n hn
  exact hn.N_eq ▸ avoid_of_schedule hn

end PC
