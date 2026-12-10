import Mathlib.Data.Nat.Bits
import Mathlib.Data.List.Basic

/-! # Common-literal propagation for finite Boolean tables

A row specifies some positive and some negative literals. A constraint is a
list of alternative rows. Discard rows incompatible with the current partial
assignment; any bit shared by all remaining rows is forced. Soundness only
uses the existence of one true row in each constraint. A propagation
schedule need not be exhaustive; a detected conflict always suffices.
-/

namespace ES107Small.Reflection

structure Row where
  pos : Nat
  neg : Nat

def Holds (v : Nat → Bool) (a : Row) : Prop :=
  (∀ i, a.pos.testBit i = true → v i = true) ∧ (∀ i, a.neg.testBit i = true → v i = false)

def joint (a b : Row) : Row := ⟨a.pos ||| b.pos, a.neg ||| b.neg⟩
def common (a b : Row) : Row := ⟨a.pos &&& b.pos, a.neg &&& b.neg⟩
def compat (a b : Row) : Bool := a.pos &&& b.neg == 0 && b.pos &&& a.neg == 0

private lemma disj {v : Nat → Bool} {p m : Nat} (hp : ∀ i, p.testBit i = true → v i = true)
    (hm : ∀ i, m.testBit i = true → v i = false) : p &&& m = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : p.testBit i = true
  · have hh : m.testBit i = false := by
      cases he : m.testBit i
      · rfl
      · have heq := (hp i h).symm.trans (hm i he)
        contradiction
    simp [hh]
  · simp_all

private lemma holds_compat {v a b} (ha : Holds v a) (hb : Holds v b) : compat a b = true := by
  simp [compat, disj ha.1 hb.2, disj hb.1 ha.2]

private lemma holds_joint {v a b} (ha : Holds v a) (hb : Holds v b) : Holds v (joint a b) := by
  constructor <;> intro i h <;> simp only [joint, Nat.testBit_or, Bool.or_eq_true] at h
  · exact h.elim (ha.1 i) (hb.1 i)
  · exact h.elim (ha.2 i) (hb.2 i)

private lemma holds_common {v a b} (h : Holds v a ∨ Holds v b) : Holds v (common a b) := by
  constructor <;> intro i hi <;> simp only [common, Nat.testBit_and, Bool.and_eq_true] at hi
  · exact h.elim (fun ha => ha.1 i hi.1) (fun hb => hb.1 i hi.2)
  · exact h.elim (fun ha => ha.2 i hi.1) (fun hb => hb.2 i hi.2)

/-- The initial accumulator can be arbitrary. In the computation we start it
with all bits set, so an empty filtered domain yields an immediate conflict. -/
def message (a : Row) (acc : Row) : List Row → Row
  | [] => acc
  | r :: rs => message a (if compat a r then common acc r else acc) rs

private lemma holds_message {v a} (ha : Holds v a) (rs : List Row) (acc : Row)
    (h : Holds v acc ∨ ∃ r ∈ rs, Holds v r) : Holds v (message a acc rs) := by
  induction rs generalizing acc with
  | nil => simpa [message] using h
  | cons r rs ih =>
    apply ih
    rcases h with h | ⟨t,ht,h⟩
    · left; split <;> first | exact holds_common (Or.inl h) | exact h
    · rcases List.mem_cons.mp ht with rfl | ht
      · left; rw [if_pos (holds_compat ha h)]; exact holds_common (Or.inr h)
      · right; exact ⟨t,ht,h⟩

def Models (v : Nat → Bool) (cs : List (List Row)) : Prop := ∀ c ∈ cs, ∃ r ∈ c, Holds v r

/-- Apply the constraints in the specified order (repetitions are allowed). -/
def sweep (seed : Row) (a : Row) : List (List Row) → Row
  | [] => a
  | c :: cs => sweep seed (joint a (message a seed c)) cs

private lemma holds_sweep {v a} (ha : Holds v a) (seed cs) (hm : Models v cs) :
    Holds v (sweep seed a cs) := by
  induction cs generalizing a with
  | nil => exact ha
  | cons c cs ih =>
    exact ih (holds_joint ha (holds_message ha _ _ (Or.inr (hm c (by simp)))))
      (fun d hd => hm d (List.mem_cons_of_mem _ hd))

def rejected (seed : Row) (cs : List (List Row)) (a : Row) : Bool :=
  let b := sweep seed a cs
  !compat b b

theorem not_rejected {v cs} (hm : Models v cs) (seed) {a} (ha : Holds v a) :
    rejected seed cs a = false := by
  simp [rejected, holds_compat (holds_sweep ha seed cs hm) (holds_sweep ha seed cs hm)]

/-- Put a list of literals into the two masks. The word is read low bit first. -/
def scatter : List Nat → Nat → Row
  | [], _ => ⟨0,0⟩
  | i :: is, w =>
    let b := 2^i
    let bit := w % 2 == 1
    joint ⟨if bit then b else 0, if bit then 0 else b⟩ (scatter is (w/2))

def word (v : Nat → Bool) : List Nat → Nat
  | [] => 0
  | i :: is => (v i).toNat + 2 * word v is

theorem holds_scatter (v : Nat → Bool) (is : List Nat) : Holds v (scatter is (word v is)) := by
  induction is with
  | nil => simp [scatter, Holds]
  | cons i is ih =>
    simp only [scatter, word]
    apply holds_joint
    · by_cases hv : v i = true
      · simp [Holds, Nat.testBit_two_pow, hv]
      · replace hv := Bool.eq_false_iff.mpr hv
        simp [Holds, Nat.testBit_two_pow, hv]
    · rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (Bool.toNat_lt _), Nat.zero_add]
      exact ih

end ES107Small.Reflection
