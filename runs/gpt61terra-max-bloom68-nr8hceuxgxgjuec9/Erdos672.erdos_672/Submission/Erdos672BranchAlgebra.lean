import Mathlib

/-!
# Exact algebra for the branch cross-ratio signatures

The polynomial identities below are used by the paper proof that the
reflection quotients have no nontrivial branch automorphisms.  We only
claim that these displayed algebraic formulas are Lean checked; the
projective-geometric deduction is not formalized in this module.
-/
namespace Erdos672BranchAlgebra

set_option maxHeartbeats 3000000

def oddSquare (j : ℚ) : ℚ := (2*j+1)^2

def crossNum (a b c d : ℚ) : ℚ := (a-c)*(b-d)

def crossDen (a b c d : ℚ) : ℚ := (a-d)*(b-c)

/-- Four consecutive odd squares have cross-ratio
`(4*(j+2)^2-1)/(3*(j+2)^2)`. -/
theorem regular_odd_square (j : ℚ) :
    3*(j+2)^2 * crossNum (oddSquare j) (oddSquare (j+1)) (oddSquare (j+2)) (oddSquare (j+3)) =
      (4*(j+2)^2-1)*crossDen (oddSquare j) (oddSquare (j+1)) (oddSquare (j+2)) (oddSquare (j+3)) := by
  dsimp [crossNum,crossDen,oddSquare]
  ring

/-- Wraparound signatures of an even number of odd squares. -/
theorem even_last_three (m : ℚ) :
    (m-3)*crossNum (oddSquare (m-3)) (oddSquare (m-2)) (oddSquare (m-1)) 1 =
      (2*m-3)*crossDen (oddSquare (m-3)) (oddSquare (m-2)) (oddSquare (m-1)) 1 := by
  dsimp [crossNum,crossDen,oddSquare]; ring

theorem even_last_two (m : ℚ) :
    (m^2*(m-3))*crossNum (oddSquare (m-2)) (oddSquare (m-1)) 1 9 =
      ((m-2)^2*(m+1))*crossDen (oddSquare (m-2)) (oddSquare (m-1)) 1 9 := by
  dsimp [crossNum,crossDen,oddSquare]; ring

theorem even_last_one (m : ℚ) :
    (m-3)*(m+2)*crossNum (oddSquare (m-1)) 1 9 25 =
      3*(m-2)*(m+1)*crossDen (oddSquare (m-1)) 1 9 25 := by
  dsimp [crossNum,crossDen,oddSquare]; ring

/-- Signatures in which the branch value at infinity occurs. -/
theorem odd_infinity_first (m : ℚ) :
    (m-1)*(oddSquare (m-3)-oddSquare (m-1)) =
      (2*m-3)*(oddSquare (m-2)-oddSquare (m-1)) := by
  dsimp [oddSquare]; ring

theorem odd_infinity_second (m : ℚ) :
    (m-2)*(oddSquare (m-1)-1) = m*(oddSquare (m-2)-1) := by
  dsimp [oddSquare]; ring

theorem odd_infinity_third (m : ℚ) :
    (m-2)*(m+1)*(oddSquare (m-1)-1) =
      m*(m-1)*(oddSquare (m-1)-9) := by
  dsimp [oddSquare]; ring

theorem odd_infinity_fourth : (1:ℚ)-25 = 3*(1-9) := by norm_num

/-- The first and last signatures for the companion quotient with an
additional branch value 0. -/
theorem companion_first : 25*crossNum 0 1 9 25 = 27*crossDen 0 1 9 25 := by
  norm_num [crossNum,crossDen]

theorem companion_odd_last_three (m : ℚ) :
    (m-1)*(2*m-5)^2*crossNum (oddSquare (m-3)) (oddSquare (m-2)) (oddSquare (m-1)) 0 =
      (2*m-3)^3*crossDen (oddSquare (m-3)) (oddSquare (m-2)) (oddSquare (m-1)) 0 := by
  dsimp [crossNum,crossDen,oddSquare]; ring

theorem companion_odd_last_two (m : ℚ) :
    (m-2)*(2*m-1)^2*crossNum (oddSquare (m-2)) (oddSquare (m-1)) 0 1 =
      m*(2*m-3)^2*crossDen (oddSquare (m-2)) (oddSquare (m-1)) 0 1 := by
  dsimp [crossNum,crossDen,oddSquare]; ring

theorem companion_odd_last_one (m : ℚ) :
    (m-2)*(m+1)*crossNum (oddSquare (m-1)) 0 1 9 =
      9*m*(m-1)*crossDen (oddSquare (m-1)) 0 1 9 := by
  dsimp [crossNum,crossDen,oddSquare]; ring

theorem companion_even_infinity_second (m : ℚ) :
    (2*m-3)^2 * oddSquare (m-1) = (2*m-1)^2 * oddSquare (m-2) := by
  dsimp [oddSquare]; ring

theorem companion_even_infinity_third (m : ℚ) :
    4*m*(m-1) * oddSquare (m-1) = (2*m-1)^2*(oddSquare (m-1)-1) := by
  dsimp [oddSquare]; ring

theorem companion_even_infinity_fourth : (0:ℚ)-9 = 9*(0-1) := by norm_num

/-- An odd-exponent denominator twist: the primitive two-term cube product
`1*8=2^3` corresponds to `7^2*f(1/7)=2^3`, not to the untwisted equation. -/
theorem cube_twist_example :
    (1 : ℕ)*(1+7)=2^3 ∧ Nat.Coprime 1 7 ∧
    ((1/7 : ℚ)*(1/7+1))=8/49 ∧
    (7 : ℚ)^2*((1/7)*(1/7+1))=2^3 := by
  norm_num

/-- Small integer portion of the two absolute-simplicity certificates.
The polynomial irreducibility and Frobenius computations are checked
separately, not asserted as consequences of this arithmetic lemma. -/
theorem absolute_certificate_arithmetic :
    Nat.Prime 113 ∧ Nat.Prime 127 ∧ Nat.Prime 131 ∧ Nat.Prime 167 ∧
    Nat.Prime 1912843 ∧ Nat.Prime 92381 ∧
    (167 : ℕ)^54 % 1912843 = 1 ∧ (167 : ℕ)^27 % 1912843 ≠ 1 ∧
    (167 : ℕ)^18 % 1912843 ≠ 1 ∧ 54*53 < 1912842 ∧
    (59 : ℕ)^62 % 92381 = 1 ∧ (59 : ℕ)^31 % 92381 ≠ 1 ∧
    (59 : ℕ)^2 % 92381 ≠ 1 ∧ 62*61 < 92380 := by
  norm_num

/-- Integer arithmetic for independent full hypellfrob-matrix certificates.
As above, the high-genus Frobenius matrices and finite-field irreducibility
are not computed in Lean. -/
theorem matrix_certificate_arithmetic :
    Nat.Prime 2053 ∧ Nat.Prime 2591 ∧ Nat.Prime 59 ∧ Nat.Prime 503 ∧
    Nat.Prime 31 ∧ Nat.Prime 827 ∧
    Nat.Prime 6373 ∧ Nat.Prime 127711 ∧ Nat.Prime 62869 ∧ Nat.Prime 5023 ∧
    (59 : ℕ)^54 % 6373=1 ∧ (59 : ℕ)^27 % 6373≠1 ∧ (59 : ℕ)^18 % 6373≠1 ∧ 54*53 < 6372 ∧
    (503 : ℕ)^54 % 127711=1 ∧ (503 : ℕ)^27 % 127711≠1 ∧ (503 : ℕ)^18 % 127711≠1 ∧ 54*53 < 127710 ∧
    (31 : ℕ)^62 % 62869=1 ∧ (31 : ℕ)^31 % 62869≠1 ∧ (31 : ℕ)^2 % 62869≠1 ∧ 62*61 < 62868 ∧
    (827 : ℕ)^62 % 5023=1 ∧ (827 : ℕ)^31 % 5023≠1 ∧ (827 : ℕ)^2 % 5023≠1 ∧ 62*61 < 5022 := by
  norm_num

/-- GCD and cross-divisibility arithmetic for the stated orders of the
length-110 quotient Jacobians at primes 113 and 131.  It does not compute
the Jacobian orders inside Lean. -/
theorem torsion_count_arithmetic :
    let A : ℕ := 27645713736575673341125953052626989391756306774916857856
    let B : ℕ := 1383636815769077074727469036140318470540413409312481738752
    let C : ℕ := 1568569901899038334691776542430509941918998291927894327296
    Nat.gcd A B=2^54 ∧ Nat.gcd A C=2^54 ∧
      A % 131 ≠ 0 ∧ B % 113 ≠ 0 ∧ C % 113 ≠ 0 := by
  norm_num

/-- GCD and cross-divisibility arithmetic for the stated length-126
Jacobian orders at good primes 127 and 139.  The Frobenius/order inputs
are PARI computations and are not computed by this Lean lemma. -/
theorem torsion_count_126_arithmetic :
    let A : ℕ := 99730285368435485717763392171330882192679306714847403311724756992
    let B : ℕ := 2746585542524332142594136800479223597692414995920807979913918283776
    let C : ℕ := 272530479696796848716265885080831717429405110813428653833706274816
    let D : ℕ := 2893276696058461472198684448106489538362330559373647049080474435584
    Nat.Prime 127 ∧ Nat.Prime 139 ∧
      Nat.gcd A B=2^62 ∧ Nat.gcd C D=2^62 ∧
      A % 139 ≠ 0 ∧ B % 127 ≠ 0 ∧ C % 139 ≠ 0 ∧ D % 127 ≠ 0 := by
  norm_num

#print axioms regular_odd_square
#print axioms even_last_three
#print axioms odd_infinity_first
#print axioms companion_odd_last_three
#print axioms cube_twist_example
#print axioms absolute_certificate_arithmetic
#print axioms matrix_certificate_arithmetic
#print axioms torsion_count_arithmetic
#print axioms torsion_count_126_arithmetic
end Erdos672BranchAlgebra
