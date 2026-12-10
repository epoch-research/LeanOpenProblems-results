import Submission.Frame

/-! Integer support certificate. `center` has scale `2 * (10^20)^2`; the factor two
clears the denominators in all three rotations. The table specifies directions, not
inequalities to assume: the kernel checks each direction against every competing label. -/

namespace Polygon97.SupportCalc

abbrev IP := ℤ × ℤ

def base (j : Fin 7) (i : Fin 8) : Label := (j, i, false, 0)

def zmul (q g : IP) : IP := (q.1*g.1 - 3*q.2*g.2, q.1*g.2 + q.2*g.1)

def zrefl (c : Bool) (p : IP) : IP := if c then (p.1, -p.2) else p

def zrot (r : Fin 3) (p : IP) : IP :=
  if r = 0 then (2*p.1, 2*p.2) else if r = 1 then (-p.1-3*p.2, p.1-p.2)
  else (-p.1+3*p.2, -p.1-p.2)

def center (a : Label) : IP :=
  zrot a.2.2.2 (zrefl a.2.2.1 (zmul (qCode a.1) (gCode a.2.1)))

/-- Rounded normals to the neighbor-to-neighbor chords in the right wing. The
second coefficient has been normalized to `10^8` in these scaled coordinates. -/
def normalX : Fin 7 → Fin 8 → ℤ := ![
  ![99295822, 99761948, 94076963, 99339431, 98894555, 99314006, 182495958, 99357720],
  ![91501967, 91915440, 86223883, 91540660, 91145845, 91518102, 93790312, 91556886],
  ![83624981, 83989627, 81990711, 83659113, 83310750, 83639214, 85970010, 83673426],
  ![81165170, 81515472, 79314771, 81197963, 80863252, 81178845, 81761017, 81211714],
  ![78374716, 78709266, 77229458, 78406036, 78086321, 78387776, 79093002, 78419170],
  ![76668282, 76993472, 74469157, 76698728, 76387925, 76680978, 77021668, 76711495],
  ![73351478, 73659065, 33362236, 73380279, 73086238, 73363488, 74262600, 73392356]]

def normal (j : Fin 7) (i : Fin 8) : IP := (normalX j i, 100000000)

def zdot (v z : IP) : ℤ := v.1*z.1 + v.2*z.2

/-- Error allowance for a projection if each center coordinate is off by at most `10^24`. -/
def allowance (v : IP) : ℤ := (|v.1| + |v.2|) * 10^24

set_option maxHeartbeats 2000000 in
private theorem checkRows (j : Fin 7) (i : Fin 8) :
    ∀ k : Fin 7, ∀ l : Fin 8, ∀ c : Bool, ∀ r : Fin 3,
      (k,l,c,r) = base j i ∨
      zdot (normal j i) (center (k,l,c,r)) + 2 * allowance (normal j i) <
        zdot (normal j i) (center (base j i)) := by
  fin_cases j <;> fin_cases i <;> decide +kernel

theorem gap (j : Fin 7) (i : Fin 8) (b : Label) (hb : b ≠ base j i) :
    zdot (normal j i) (center b) + 2 * allowance (normal j i) <
      zdot (normal j i) (center (base j i)) :=
  (checkRows j i b.1 b.2.1 b.2.2.1 b.2.2.2).resolve_left hb

end Polygon97.SupportCalc
