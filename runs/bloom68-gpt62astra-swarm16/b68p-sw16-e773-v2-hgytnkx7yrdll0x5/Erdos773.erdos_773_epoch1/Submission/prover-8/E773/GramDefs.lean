import Submission.E773.Base

/-! Ordered atom-pair lift to a common product coordinate. -/
noncomputable section
namespace E773.Gram
open Finset Complex

abbrev Atom := ℝ × ℝ
abbrev Pair := Atom × Atom

def cut (Y : ℕ) (x : ℝ) : ℂ := if x ≠ 0 ∧ |x| ≤ (rootN Y : ℝ) then 1 else 0
def val (Y : ℕ) (a : Atom) (z : ℤ) : ℂ := cut Y (z:ℝ) * chirp a.1 a.2 z

def sig (b : Pair) : ℝ := b.1.1 + b.2.1
def tau (b : Pair) : ℝ := 2*(b.1.1-b.2.1)
def linP (b : Pair) : ℝ := b.1.2 + b.2.2
def linH (b : Pair) : ℝ := b.1.2 - b.2.2

structure Rat3 where
  q : ℕ
  A : ℤ
  B : ℤ
  C : ℤ
  q_pos : 0 < q

def fits (Y H : ℕ) (b : Pair) (r : Rat3) : Prop := r.q ≤ H ∧
    |sig b - r.A/(r.q:ℝ)| *(rootN Y:ℝ)^2 ≤ H ∧
    |linP b - r.B/(r.q:ℝ)| *(rootN Y:ℝ) ≤ H ∧
    |linH b - r.C/(r.q:ℝ)| *(rootN Y:ℝ) ≤ H

def Maj (Y H j : ℕ) (t : ℝ) : Prop := ∃ q : ℕ, 0 < q ∧ q ≤ H ∧
    ∃ a : ℤ, |t-a/(q:ℝ)| *(rootN Y:ℝ)^j ≤ H

def bigBox (Y : ℕ) : Finset ℤ := intBox (rootN Y*Y)

def pairAt (Y m n : ℕ) (b : Pair) (x v : ℤ) : ℂ :=
    val Y b.1 (L1 m n x v) * val Y b.2 (L2 m n x v)

def liftAt (Y m : ℕ) (b : Pair) (r : Rat3) (x y : ℤ) : ℂ :=
    let u : ℝ := (m:ℝ)*(x:ℝ)
    let v : ℝ := (y:ℝ)/m
    let w : ℝ := (m.gcdA r.q:ℝ)*(y:ℝ)
    let a := (r.A:ℝ)/(r.q:ℝ)
    let p := (r.B:ℝ)/(r.q:ℝ)
    let h := (r.C:ℝ)/(r.q:ℝ)
    cut Y (u+v) * cut Y (u-v) * e ((sig b-a)*(u^2+v^2)+(linP b-p)*u+(linH b-h)*v) *
      e (a*(u^2+w^2)+p*u+h*w) * e (tau b*(x:ℝ)*(y:ℝ))

def thin (Y m n : ℕ) (b c : Pair) : ℂ :=
   (∑ x ∈ paramBox Y, ∑ v ∈ paramBox Y, pairAt Y m n b x v * star (pairAt Y n m c x v))/(longU Y:ℂ)^2

def dense (Y m n : ℕ) (b c : Pair) (r s : Rat3) : ℂ :=
   (∑ x ∈ paramBox Y, ∑ y ∈ bigBox Y, liftAt Y m b r x y * star (liftAt Y n c s x y)) / ((longU Y:ℂ)^2*m*n)

def rowMean (Y m : ℕ) (b : Pair) (r : Rat3) : ℂ :=
    (∑ x ∈ paramBox Y, ∑ y ∈ bigBox Y, liftAt Y m b r x y) / (rootN Y:ℂ)^2

def parityTarget (Y : ℕ) (b : Pair) : ℂ :=
    (∑ a ∈ rootBox Y, ∑ c ∈ rootBox Y, if a % 2 = c % 2 then val Y b.1 a * val Y b.2 c else 0) / (rootN Y:ℂ)^2

end E773.Gram
