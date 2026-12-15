import Mathlib

/-!
Finite four-prime lift sieve for the twelve-factor genus-two quotient.
The 64 squareclass vectors are transcribed from the independently verified
Sage descent.  This file checks only the finite arithmetic, not the
arithmetic-to-Selmer map or the rational-point classification.
-/
namespace Erdos672TwelveSieveChecks
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def twelveClasses : List (List ℤ) := [
  [1, 1, 1, 1, 1], -- 000000
  [14, 6, 14, -14, -21], -- 000001
  [3, -5, -30, -1, -2], -- 000010
  [42, -30, -105, 14, 42], -- 000011
  [7, 5, 70, -14, -7], -- 000100
  [2, 30, 5, 1, 3], -- 000101
  [21, -1, -21, 14, 14], -- 000110
  [6, -6, -6, -1, -6], -- 000111
  [42, 10, 3, -70, -2], -- 001000
  [3, 15, 42, 5, 42], -- 001001
  [14, -2, -10, 70, 1], -- 001010
  [1, -3, -35, -5, -21], -- 001011
  [6, 2, 210, 5, 14], -- 001100
  [21, 3, 15, -70, -6], -- 001101
  [2, -10, -7, -5, -7], -- 001110
  [7, -15, -2, 70, 3], -- 001111
  [2, -3, -10, -5, -3], -- 010000
  [7, -2, -35, 70, 7], -- 010001
  [6, 15, 3, 5, 6], -- 010010
  [21, 10, 42, -70, -14], -- 010011
  [14, -15, -7, 70, 21], -- 010100
  [1, -10, -2, -5, -1], -- 010101
  [42, 3, 210, -70, -42], -- 010110
  [3, 2, 15, 5, 2], -- 010111
  [21, -30, -30, 14, 6], -- 011000
  [6, -5, -105, -1, -14], -- 011001
  [7, 6, 1, -14, -3], -- 011010
  [2, 1, 14, 1, 7], -- 011011
  [3, -6, -21, -1, -42], -- 011100
  [42, -1, -6, 14, 2], -- 011101
  [1, 30, 70, 1, 21], -- 011110
  [14, 5, 5, -14, -1], -- 011111
  [105, -2, -42, -7, -35], -- 100000
  [30, -3, -3, 2, 15], -- 100001
  [35, 10, 35, 7, 70], -- 100010
  [10, 15, 10, -2, -30], -- 100011
  [15, -10, -15, 2, 5], -- 100100
  [210, -15, -210, -7, -105], -- 100101
  [5, 2, 2, -2, -10], -- 100110
  [70, 3, 7, 7, 210], -- 100111
  [10, -5, -14, 10, 70], -- 101000
  [35, -30, -1, -35, -30], -- 101001
  [30, 1, 105, -10, -35], -- 101010
  [105, 6, 30, 35, 15], -- 101011
  [70, -1, -5, -35, -10], -- 101100
  [5, -6, -70, 10, 210], -- 101101
  [210, 5, 6, 35, 5], -- 101110
  [15, 30, 21, -10, -105], -- 101111
  [210, 6, 105, 35, 105], -- 110000
  [15, 1, 30, -10, -5], -- 110001
  [70, -30, -14, -35, -210], -- 110010
  [5, -5, -1, 10, 10], -- 110011
  [30, 30, 6, -10, -15], -- 110100
  [105, 5, 21, 35, 35], -- 110101
  [10, -6, -5, 10, 30], -- 110110
  [35, -1, -70, -35, -70], -- 110111
  [5, 15, 35, -2, -210], -- 111000
  [70, 10, 10, 7, 10], -- 111001
  [15, -3, -42, 2, 105], -- 111010
  [210, -2, -3, -7, -5], -- 111011
  [35, 3, 2, 7, 30], -- 111100
  [10, 2, 7, -2, -70], -- 111101
  [105, -15, -15, -7, -15], -- 111110
  [30, -10, -210, 2, 35] -- 111111
]

def roots : List ℤ := [-56,-24,-14,56,84]

def chi (p : ℕ) (x : ℤ) : ℤ :=
  if x % (p : ℤ) = 0 then 0
  else if (List.range p).any (fun n => ((n : ℤ)^2 % (p : ℤ)) == (x % (p : ℤ)))
       then 1 else -1

def realCompatible (x : ℤ) (c : List ℤ) : Bool :=
  (roots.zip c).all (fun (a,v) => (decide (a < x) : Bool) == (decide (0 < v) : Bool))

/-- Find the reduction of X=-1344/(S²-25), when the denominator is nonzero. -/
def xResidue (p s : ℕ) : Option ℕ :=
  (List.range p).find? (fun x =>
    ((((s : ℤ)^2-25)*(x : ℤ)+1344) % (p : ℤ)) == 0)

def locallyCompatible (p : ℕ) (c : List ℤ) : Bool :=
  c.all (fun v => chi p v == 1) ||
  (roots.zip c).all (fun (a,v) => chi p (-a) == chi p v) ||
  (List.range p).any (fun s =>
    match xResidue p s with
    | none => false
    | some x => (roots.zip c).all (fun (a,v) =>
        let w := chi p ((x : ℤ)-a)
        w == 0 || w == chi p v))

def twelveSieve (x : ℤ) : List (List ℤ) :=
  twelveClasses.filter (fun c => realCompatible x c && locallyCompatible 11 c &&
    locallyCompatible 13 c && locallyCompatible 17 c && locallyCompatible 19 c)

theorem sieve_first : twelveSieve 54 =
    [[14,6,14,-14,-21], [7,5,70,-14,-7], [42,10,3,-70,-2]] := by decide

theorem sieve_second : twelveSieve 100 =
    [[1,1,1,1,1], [35,3,2,7,30]] := by decide

theorem sieve_third : twelveSieve (-44) =
    [[2,-3,-10,-5,-3], [105,-2,-42,-7,-35], [35,-30,-1,-35,-30]] := by decide

theorem sieve_positive : twelveSieve (-7) =
    [[14,6,14,-14,-21], [7,5,70,-14,-7], [42,10,3,-70,-2]] := by decide

#print axioms sieve_first
#print axioms sieve_second
#print axioms sieve_third
#print axioms sieve_positive
end Erdos672TwelveSieveChecks
