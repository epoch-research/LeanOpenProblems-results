import Submission.BlockDefs

/-! Spaced bit masks. Every index is stored in the low bit of a 16-bit digit; since a
catalogue has fewer than 65535 entries, reduction modulo 65535 counts selected entries. -/
namespace Erdos1020.Blocks.Mixed
open Finset

def mark (i : ℕ) : ℕ := 1 <<< (16*i)
def has (x i : ℕ) : Bool := x.testBit (16*i)
def sub (x y : ℕ) : Bool := x &&& y == x

def mask (n : ℕ) (f : ℕ → Bool) : ℕ := match n with
  | 0 => 0
  | k+1 => (if f k then mark k else 0) ||| mask k f

lemma mark_bit (i j : ℕ) : (mark i).testBit j = decide (16*i = j) := by
  simp [mark, Nat.shiftLeft_eq, Nat.testBit_two_pow]

lemma mask_bit {n j : ℕ} {f : ℕ → Bool} : (mask n f).testBit j ↔
    ∃ i, i < n ∧ f i ∧ 16*i = j := by
  induction n with
  | zero => simp [mask]
  | succ n ih =>
    simp only [mask, Nat.testBit_or, Bool.or_eq_true, ih]
    by_cases h : f n <;> simp [h, mark_bit] <;> grind

@[simp] lemma has_mask {n i : ℕ} {f : ℕ → Bool} : has (mask n f) i ↔ i < n ∧ f i := by
  unfold has
  rw [mask_bit]; constructor
  · rintro ⟨j,hj,h,h'⟩; have : i = j := by omega
    subst i; exact ⟨hj,h⟩
  · exact fun ⟨h,g⟩ => ⟨i,h,g,rfl⟩

@[simp] lemma has_mark {i j : ℕ} : has (mark i) j ↔ i = j := by simp [has, mark_bit]
@[simp] lemma has_or {x y i : ℕ} : has (x ||| y) i ↔ has x i ∨ has y i := by simp [has]
@[simp] lemma has_and {x y i : ℕ} : has (x &&& y) i ↔ has x i ∧ has y i := by simp [has]
@[simp] lemma has_zero {i : ℕ} : ¬has 0 i := by simp [has]

lemma sub_iff {x y : ℕ} : sub x y ↔ ∀ j, x.testBit j → y.testBit j := by
  simp only [sub, beq_iff_eq]
  constructor
  · intro h j hj; have := congrArg (fun z : ℕ => z.testBit j) h
    simpa [hj] using this
  · intro h; apply Nat.eq_of_testBit_eq; intro i
    cases hx : x.testBit i <;> simp_all

lemma sub_has {x y i : ℕ} (h : sub x y) (hx : has x i) : has y i := sub_iff.mp h _ hx

/-- The mathematical subset of indices represented by a mask. -/
def idx (n X : ℕ) := (range n).filter (fun i => has X i)
@[simp] lemma mem_idx {i n X : ℕ} : i ∈ idx n X ↔ i < n ∧ has X i := by simp [idx]

lemma idx_card {n X : ℕ} (hn : n < 65535) (hs : sub X (mask n (fun _ => true))) :
    (idx n X).card = X % 65535 := by
  let s := idx n X
  have hh : X.bitIndices.toFinset = s.image (fun i => 16*i) := by
    ext j; simp only [List.mem_toFinset, Nat.mem_bitIndices, mem_image]
    constructor
    · intro hj
      obtain ⟨i,hi,_,eq⟩ := mask_bit.mp (sub_iff.mp hs _ hj)
      subst j; exact ⟨i,mem_idx.mpr ⟨hi,hj⟩,rfl⟩
    · rintro ⟨i,hi,rfl⟩; exact (mem_idx.mp hi).2
  have hX := Finset.sum_toFinset_bitIndices_two_pow X
  rw [hh, sum_image (by intro a _ b _ h; exact (by simpa using h : a = b))] at hX
  have hc : s.card < 65535 := lt_of_le_of_lt (by simpa [s,idx] using
    (card_le_card (filter_subset (fun i => has X i = true) (range n)))) hn
  change s.card = _
  rw [← hX, sum_nat_mod]
  have hh' (i : ℕ) : 2^(16*i) % 65535 = 1 := by
    rw [pow_mul, Nat.pow_mod]; norm_num
  simp [hh', Nat.mod_eq_of_lt hc]

def allN (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => f k && allN f k
lemma of_allN {n i : ℕ} {f : ℕ → Bool} (h : allN f n) (hi : i < n) : f i := by
  induction n with
  | zero => omega
  | succ k ih =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hh | rfl
    · exact ih h₂ hh
    · exact h₁

end Erdos1020.Blocks.Mixed
