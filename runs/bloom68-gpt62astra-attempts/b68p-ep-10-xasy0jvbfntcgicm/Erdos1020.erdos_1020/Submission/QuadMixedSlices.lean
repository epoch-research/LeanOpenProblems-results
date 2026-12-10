import Submission.QuadMixedPrice

/-! Three small vertex-column lookup tables suffice for every subset query in
a terminal price check. Each table has just 32 entries. -/
namespace Erdos1020.Blocks.Mixed

def chunk (d : Book) (off S : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => (if S.testBit i then d.inc (off+i) else 0) ||| chunk d off S i

lemma hits_add (d : Book) (S off k : ℕ) : hits d S (off+k) = chunk d off (S >>> off) k ||| hits d S off := by
  induction k with
  | zero => simp [chunk]
  | succ k ih => rw [Nat.add_succ,hits,chunk,ih,Nat.testBit_shiftRight,Nat.or_assoc]

lemma chunk_mod (d : Book) (S off k : ℕ) : chunk d off (S % (2^k)) k = chunk d off S k := by
  have gen (m : ℕ) (hm : m ≤ k) : chunk d off (S % (2^k)) m = chunk d off S m := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [chunk,Nat.testBit_mod_two_pow,decide_eq_true (show m < k by omega),Bool.true_and,ih (by omega)]
  exact gen k le_rfl

def tableWithin (d : Book) (lo mid hi : ℕ → ℕ) (S : ℕ) : ℕ :=
  let t := 32767 ^^^ S
  minus d d.top (hi ((t >>> 10)%32) ||| mid ((t >>> 5)%32) ||| lo (t%32))

lemma tableWithin_eq {d : Book} (hd : d.m = 15) {lo mid hi : ℕ → ℕ}
    (hl : ∀ v < 32, lo v = chunk d 0 v 5) (hm : ∀ v < 32, mid v = chunk d 5 v 5) (hh : ∀ v < 32, hi v = chunk d 10 v 5) : tableWithin d lo mid hi = within d := by
  funext S; let t := 32767 ^^^ S
  change minus d d.top (hi ((t >>> 10)%32) ||| mid ((t >>> 5)%32) ||| lo (t%32)) = _
  rw [hl _ (Nat.mod_lt _ (by decide)),hm _ (Nat.mod_lt _ (by decide)),hh _ (Nat.mod_lt _ (by decide))]
  unfold within; rw [hd]; change _ = minus d d.top (hits d t 15)
  have h0 : hits d t 5 = chunk d 0 t 5 := by
    simpa only [Nat.zero_add,Nat.shiftRight_zero,show hits d t 0 = 0 by rfl,Nat.or_zero] using hits_add d t 0 5
  have sm (o x : ℕ) : chunk d o (x%32) 5 = chunk d o x 5 := chunk_mod d x o 5
  rw [hits_add d t 10 5,hits_add d t 5 5,h0,sm,sm,sm]; ac_rfl

/-- Both endpoints use exactly the same four block counts. -/
def priced (d : Book) (k : ℕ) (inv within' : ℕ → ℕ) (p u : Price) (w I : ℕ) :=
  let L := d.link &&& I; let G := d.core &&& (d.top ^^^ I); let A := choices d I w; let S := (2^d.m-1) ^^^ (d.row w).pts
  funded d 27 p w L G && funded d 28 u w L G && scan (fun a =>
    let m := missed d a; let z := within' ((d.row w).pts ||| (d.row a).pts)
    let la := mass L m; let ga := mass G m; let li := mass L z; let gi := mass G z
    ((cellPrice d p a ≤ cost 27 la li ga gi) && (cellPrice d u a ≤ cost 28 la li ga gi)) || lastTwo d k inv I A S a) k 0 A

lemma priced_eq (d : Book) (k : ℕ) (inv : ℕ → ℕ) (p u : Price) (w I : ℕ) :
    priced d k inv (within d) p u w I = checkPrice d k inv p u w I := rfl

end Erdos1020.Blocks.Mixed
