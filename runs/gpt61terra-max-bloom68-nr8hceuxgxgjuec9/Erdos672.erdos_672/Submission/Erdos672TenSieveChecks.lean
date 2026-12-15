import Mathlib

/-!
Exact finite Legendre-symbol sieve for the ten-factor reflection quotient.
The 32 listed vectors are the global squareclasses output by the independent
Sage descent.  This file checks the finite sieve only.  It does not prove
that rational points yield these vectors or satisfy the local conditions.
-/
namespace Erdos672TenSieveChecks
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def tenClasses : List (List ℤ) := [
  [1, 1, 1, 1, 1], -- 00000
  [10, 2, 1, -2, -10], -- 00001
  [3, 10, 6, -10, -2], -- 00010
  [30, 5, 6, 5, 5], -- 00011
  [6, 1, 14, -6, -14], -- 00100
  [15, 2, 14, 3, 35], -- 00101
  [2, 10, 21, 15, 7], -- 00110
  [5, 5, 21, -30, -70], -- 00111
  [2, -10, -1, -10, -2], -- 01000
  [5, -5, -1, 5, 5], -- 01001
  [6, -1, -6, 1, 1], -- 01010
  [15, -2, -6, -2, -10], -- 01011
  [3, -10, -14, 15, 7], -- 01100
  [30, -5, -14, -30, -70], -- 01101
  [1, -1, -21, -6, -14], -- 01110
  [10, -2, -21, 3, 35], -- 01111
  [5, -2, -6, -3, -5], -- 10000
  [2, -1, -6, 6, 2], -- 10001
  [15, -5, -1, 30, 10], -- 10010
  [6, -10, -1, -15, -1], -- 10011
  [30, -2, -21, 2, 70], -- 10100
  [3, -1, -21, -1, -7], -- 10101
  [10, -5, -14, -5, -35], -- 10110
  [1, -10, -14, 10, 14], -- 10111
  [10, 5, 6, 30, 10], -- 11000
  [1, 10, 6, -15, -1], -- 11001
  [30, 2, 1, -3, -5], -- 11010
  [3, 1, 1, 6, 2], -- 11011
  [15, 5, 21, -5, -35], -- 11100
  [6, 10, 21, 10, 14], -- 11101
  [5, 2, 14, 2, 70], -- 11110
  [2, 1, 14, -1, -7] -- 11111
]

def roots : List ℤ := [1,9,25,49,81]

def chi (p : ℕ) (x : ℤ) : ℤ :=
  if x % (p : ℤ) = 0 then 0
  else if (List.range p).any (fun n => ((n : ℤ)^2 % (p : ℤ)) == (x % (p : ℤ)))
       then 1 else -1

def realCompatible (u : ℤ) (c : List ℤ) : Bool :=
  (roots.zip c).all (fun (a,v) => (decide (a < u) : Bool) == (decide (0 < v) : Bool))

def locallyCompatible (p : ℕ) (c : List ℤ) : Bool :=
  c.all (fun v => chi p v == 1) ||
  (List.range p).any (fun s =>
    (roots.zip c).all (fun (a,v) =>
      let w := chi p ((s : ℤ)^2-a)
      w == 0 || w == chi p v))

def tenSieve (u : ℤ) : List (List ℤ) :=
  tenClasses.filter (fun c => realCompatible u c && locallyCompatible 11 c &&
    locallyCompatible 13 c && locallyCompatible 17 c)

/-- The finite local sieve leaves just the two classes in the first chamber. -/
theorem sieve_first : tenSieve 4 =
    [[2,-10,-1,-10,-2], [5,-2,-6,-3,-5]] := by decide

/-- The finite local sieve leaves just the two classes in the middle chamber. -/
theorem sieve_middle : tenSieve 36 =
    [[3,10,6,-10,-2], [6,1,14,-6,-14]] := by decide

/-- The finite local sieve leaves just zero and the last branch class. -/
theorem sieve_positive : tenSieve 100 =
    [[1,1,1,1,1], [5,2,14,2,70]] := by decide

#print axioms sieve_first
#print axioms sieve_middle
#print axioms sieve_positive
end Erdos672TenSieveChecks
