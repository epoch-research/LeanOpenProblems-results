import Submission.CoreCertColumns

/-! # Packed integer preconditioner and row certificate checker

Packing is just a way of writing fixed integer entries compactly in Lean. The modulus and bias
imply the entry bound for every possible word. No properties of the algorithm used to guess
these words are assumed: each surviving row carries its own kernel-checked defect test.
-/

namespace E97Core.Cert
set_option exponentiation.threshold 4096

/-- A word contains eight 419-bit unsigned fields, interpreted with a bias of `2^418`. -/
def unpack (words : List ℕ) (e : Row) : ℤ :=
  (((words.getD (e.val / 8) 0 / 2 ^ ((e.val % 8) * 419)) % 2 ^ 419 : ℕ) : ℤ) - 2 ^ 418

theorem unpack_bound (words : List ℕ) (e : Row) : |unpack words e| ≤ 2 ^ 198 * U := by
  let x := words.getD (e.val / 8) 0 / 2 ^ ((e.val % 8) * 419)
  have h := Nat.mod_lt x (by decide : 0 < 2 ^ 419)
  have hz : (0 : ℤ) ≤ ((x % 2^419 : ℕ) : ℤ) := Int.natCast_nonneg _
  have hl : ((x % 2^419 : ℕ) : ℤ) < (2 : ℤ)^419 := by exact_mod_cast h
  change |((x % 2^419 : ℕ) : ℤ) - 2^418| ≤ 2 ^ 198 * U
  rw [abs_le]; norm_num [U] at hl ⊢; omega

/-- Sequential scan of an indexed list; this avoids repeatedly indexing the columns by hand. -/
def checkAll {α : Type} (p : ℕ → α → Bool) (i : ℕ) : List α → Bool
  | [] => true
  | x::xs => p i x && checkAll p (i+1) xs

theorem checkAll_sound {α : Type} (p : ℕ → α → Bool) (xs : List α) (d : α)
    (i k : ℕ) (hk : k < xs.length) (h : checkAll p i xs = true) :
    p (i+k) (xs.getD k d) = true := by
  induction xs generalizing i k with
  | nil => simp at hk
  | cons x xs ih =>
    have h' : p i x = true ∧ checkAll p (i+1) xs = true := by
      simpa only [checkAll, Bool.and_eq_true] using h
    cases k with
    | zero => simpa only [Nat.add_zero, List.getD_cons_zero] using h'.1
    | succ k =>
      have ht := ih (i+1) k (by simpa using hk) h'.2
      simpa only [List.getD_cons_succ, Nat.add_assoc, Nat.add_one, Nat.succ_add,
        Nat.add_succ, Nat.zero_add] using ht

def rowP (words : List ℕ) (r a : ℕ) (s : Column) : Bool :=
  decide (|colDot (unpack words) s - (if r = a then U*D*K else 0)| * 2^200 ≤ U*D*K)

/-- `words` encode one row whose tests succeeded for every column. -/
structure CheckedRow where
  idx : ℕ
  words : List ℕ
  ok : checkAll (rowP words idx) 0 columns = true

theorem CheckedRow.bound (b : CheckedRow) (a : Row) :
    |colDot (unpack b.words) (column a) - (if b.idx = a.val then U*D*K else 0)|
      * 2^200 ≤ U*D*K := by
  have h := checkAll_sound _ columns [] 0 a.val (by rw [columns_length]; exact a.isLt) b.ok
  rw [Nat.zero_add] at h
  exact of_decide_eq_true h

end E97Core.Cert
