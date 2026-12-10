import Submission.Proof.HostFreeze29
import Submission.Proof.Volume27
/-! # True support for dyadic partitions of a frozen Selberg square -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Dyad27
open Finset HostFreeze29 Volume27 ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius
noncomputable section

/-- All indices chosen before varying either tag or cofactor. -/
structure Shell where
  g : ℕ
  r : ℕ
  E : ℕ
  E' : ℕ
  j : ℕ
  k : ℕ
  deriving DecidableEq

def Shell.K (z : Shell) := z.g*z.r
def Shell.X (z : Shell) (R : ℕ) := R/z.K

def shell (b : Rect) : Shell := ⟨b.a 0,b.a 1,b.a 2,b.a 3,b.j 0,b.j 1⟩

abbrev Pair := ℕ × ℕ
abbrev Quad := Pair × Pair

/-- Original two independent banks of pairs. Both projected product cutoffs are internal. -/
def quads (C : Palette) (A B : Arm) (R : ℕ) (z : Shell) : Finset Quad :=
  pairBank C A z.j z.K (z.X R) z.E ×ˢ pairBank C B z.k z.K (z.X R) z.E'

def addr (z : Shell) (large : Bool) (x : Quad) : Rect :=
  if large then Rect.pack z.g z.r z.E z.E' 1 x.2.1 x.2.2 z.j z.k (Nat.log 2 x.1.1) (Nat.log 2 x.1.2)
  else Rect.pack z.g z.r z.E z.E' x.1.1 x.2.1 1 z.j z.k (Nat.log 2 x.1.2) (Nat.log 2 x.2.2)

@[simp] theorem shell_addr (z : Shell) (large : Bool) (x : Quad) : shell (addr z large x) = z := by
  cases large <;> simp [shell, addr, Rect.pack]

/-- Only rectangles containing an actual admissible quadruple are retained. -/
def active (C : Palette) (A B : Arm) (R : ℕ) (z : Shell) (large : Bool) : Finset Rect :=
  (quads C A B R z).image (addr z large)

/-- The unary cut is literally the integer dyad `[2^u, 2*2^u)`; see `bins_iff`. -/
def bins (S : Finset ℕ) (u : ℕ) := S.filter (fun n ↦ Nat.log 2 n = u)

def clipped (S : Finset ℕ) (u : ℕ) (A : Arm) (j K X E p : ℕ) :=
  (bins S u).filter (fun n ↦ Slab A j K X E (p*n))

/-- Original nested pnSums, without the six-variable prefactor. -/
def raw (C : Palette) (A B : Arm) (R : ℕ) (z : Shell) (Z : Quad → ℝ) : ℝ :=
  pnSum C A z.j z.K (z.X R) z.E (fun p n ↦
    pnSum C B z.k z.K (z.X R) z.E' (fun p' t ↦ Z ((p,n),(p',t))))

/-- Signed fixed factors outside the nested pnSums. -/
def shellPref (z : Shell) : ℝ := (μ z.r : ℝ) * (offAmp z.j z.K z.E * offAmp z.k z.K z.E')

/-- Unary coefficients on the two further frozen coordinates. -/
def axisPref (b : Rect) (large : Bool) : ℝ :=
  if large then weight (b.a 5) * weight (b.a 6) else weight (b.a 4) * weight (b.a 5)

/-- In the high mode the tag and cofactor of the first arm vary. The right arm is fixed.
In the other mode the two cofactors vary and the tags are both frozen. -/
def cell (C : Palette) (A B : Arm) (R : ℕ) (b : Rect) (large : Bool) (Z : Quad → ℝ) : ℝ :=
  let z := shell b
  if large then
    ∑ p ∈ bins (tagBank C A z.j z.K) (b.h 0),
      ∑ n ∈ bins (restBank C A z.j z.K (z.X R)) (b.h 1),
        if Slab A z.j z.K (z.X R) z.E (p*n) then weight p * weight n * Z ((p,n),(b.a 5,b.a 6)) else 0
  else
    ∑ n ∈ clipped (restBank C A z.j z.K (z.X R)) (b.h 0) A z.j z.K (z.X R) z.E (b.a 4),
      ∑ t ∈ clipped (restBank C B z.k z.K (z.X R)) (b.h 1) B z.k z.K (z.X R) z.E' (b.a 5),
        weight n * weight t * Z ((b.a 4,n),(b.a 5,t))

def test (C : Palette) (z : Shell) (D : ℕ → ℝ) (x : Quad) : ℝ :=
  D (offMod C z.g z.r z.E z.E' * matchMod C z.g z.r x.1.1 x.1.2 x.2.1 x.2.2)

end
end Erdos970.Dyad27
