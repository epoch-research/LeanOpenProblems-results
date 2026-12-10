import Submission.Fivefold.Rules

/-! # Sound domain restriction for the chart

A `Trace` is just a branching schedule. Its pair indices do *not* assert
any facts about the geometry. `revise` computes the applicable relation
from the coordinates. `cut` partitions the domain of one entire list:
both children must refute, even on a site where two names are possible.
-/

namespace Erdos508.Fivefold.Check
open Chart

private def joinUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => joinUpTo f n ||| f n

private theorem bit_joinUpTo {f : Nat → Nat} {i n b : Nat} (hi : i < n)
    (hb : (f i).testBit b = true) : (joinUpTo f n).testBit b = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : i = n
    · subst i; simp [joinUpTo, hb]
    · simp [joinUpTo, ih (by omega)]

/-- Domain of all partners of this source mask. -/
private def supports (r : Rel) (a : Code) : Nat :=
  joinUpTo (fun j => if compatible r a (Fin.ofNat 32 j) then 2^j else 0) 32

/-- Union of supports of all source masks still present. -/
private def partners (r : Rel) (D : Nat) : Nat :=
  joinUpTo (fun i => if D.testBit i then supports r (Fin.ofNat 32 i) else 0) 32

private theorem partners_ok {r : Rel} {D : Nat} {a b : Code} (ha : D.testBit a.val = true)
    (hab : compatible r a b = true) : (partners r D).testBit b.val = true := by
  apply bit_joinUpTo a.isLt
  simp only [ha, if_true, Fin.ofNat_val_eq_self]
  apply bit_joinUpTo b.isLt
  simp only [Fin.ofNat_val_eq_self, hab, if_true, Nat.testBit_two_pow_self]

abbrev Board := Vector Nat 72

def Fits (X : Site → Code) (D : Board) : Prop := ∀ i : Site, D[i.val].testBit (X i).val = true

def initial : Board := Vector.ofFn initDom

theorem Model.fits_initial {X : Site → Code} (h : Model X) : Fits X initial := by
  intro i; simpa [initial] using h.dom i

private theorem fits_update {X : Site → Code} {D : Board} {i : Site} {d : Nat}
    (h : Fits X D) (hd : d.testBit (X i).val = true) : Fits X (D.set i.val d i.isLt) := by
  intro j; by_cases eq : i = j
  · subst j; simpa using hd
  · simpa only [Vector.getElem_set_ne i.isLt j.isLt (Fin.val_ne_of_ne eq)] using h j

private def revise (D : Board) (ij : Site × Site) : Board :=
  let (i,j) := ij
  D.set j.val (D[j.val] &&& partners (relation i j) D[i.val]) j.isLt

private theorem revise_ok {X : Site → Code} (h : Model X) {D : Board} (fit : Fits X D)
    (ij : Site × Site) : Fits X (revise D ij) := by
  obtain ⟨i,j⟩ := ij
  apply fits_update fit; simp [fit j, partners_ok (fit i) (h.edge i j)]

private theorem sweep_ok {X : Site → Code} (h : Model X) {D : Board} (fit : Fits X D)
    (steps : List (Site × Site)) : Fits X (steps.foldl revise D) := by
  induction steps generalizing D with
  | nil => exact fit
  | cons ij rest ih => exact ih (revise_ok h fit ij)

inductive Trace where
  | empty (i : Site)
  | sweep (steps : List (Site × Site)) (cont : Trace)
  | cut (i : Site) (mask : Code) (yes no : Trace)

def Trace.check : Trace → Board → Bool
  | .empty i, D => D[i.val] == 0
  | .sweep steps t, D => t.check (steps.foldl revise D)
  | .cut i m y n, D =>
    let hit := D[i.val] &&& 2^m.val
    y.check (D.set i.val hit i.isLt) && n.check (D.set i.val (D[i.val] ^^^ hit) i.isLt)

theorem Trace.refutes {X : Site → Code} (h : Model X) (t : Trace) {D : Board}
    (ok : t.check D = true) (fit : Fits X D) : False := by
  induction t generalizing D with
  | empty i =>
    have he : D[i.val] = 0 := beq_iff_eq.mp ok
    have hf := fit i; simp [he] at hf
  | sweep steps t ih => exact ih ok (sweep_ok h fit steps)
  | cut i m y n iy inn =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    by_cases hm : m.val = (X i).val
    · exact iy left (fits_update fit (by simp [fit i, hm]))
    · exact inn right (fits_update fit (by simp [fit i, hm]))

end Erdos508.Fivefold.Check
