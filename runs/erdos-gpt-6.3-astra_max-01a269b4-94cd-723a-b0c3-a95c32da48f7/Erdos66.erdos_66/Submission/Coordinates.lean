import Submission.Scales

/-! # Coordinates

At block `a` we use CRT digits below `P a` and one high integer.
The choice of section used for defining that integer is slowly changed,
so that at a change of modulus the old high integer records the new digit.
-/
namespace Erdos66.Book
open Finset
noncomputable section

variable (B : Book)

instance (i : ℕ) : Fact (B.D i).Prime := ⟨B.prime i⟩

def Same (I : Finset ℕ) (x y : ℤ) : Prop :=
  ∀ i ∈ I, (x : ZMod (B.D i)) = (y : ZMod (B.D i))

def atom (j i : ℕ) (x : ℤ) : ℤ :=
  let p := B.moduli ((range j).erase i)
  (p:ℤ) * (((x : ZMod (B.D i)) / (p : ZMod (B.D i))).val : ℤ)

def jump (j i : ℕ) (x : ℤ) : ℤ := B.atom (j+1) i x / B.base j

def chop (k : ℕ) (e : ℤ) : ℤ := (2:ℤ)^k * (e / 2^k)

def part (a i : ℕ) (x : ℤ) : ℤ :=
  B.atom (B.hi a) i x + B.P a * chop (B.bits a) (B.jump (B.hi a) i x)

def sect (a : ℕ) (x : ℤ) : ℤ := ∑ i ∈ range (B.hi a), B.part a i x

def high (a : ℕ) (x : ℤ) : ℤ := (x - B.sect a x) / B.P a

def rounded (a : ℕ) (x : ℤ) : ℤ := (B.P a:ℤ) * B.high a x

def low (a : ℕ) (x : ℤ) : ℕ := (x % B.C a).toNat

end
end Erdos66.Book
