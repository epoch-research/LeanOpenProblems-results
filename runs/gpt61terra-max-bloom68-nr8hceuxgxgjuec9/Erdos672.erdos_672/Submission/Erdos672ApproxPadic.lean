import Mathlib

/-!
# Erdős 672: exact approximation identities and countermodels

This is a partial arithmetic certificate, not a proof or counterexample for
Erdős 672.  It does not import or alter the specification.  The displayed
positive primitive examples satisfy the explicitly stated congruences but do
**not** have perfect-power AP products.
-/

namespace Erdos672ApproxPadic

def F4 (n d : ℤ) : ℤ := n * (n+d) * (n+2*d) * (n+3*d)
def P4 (n d : ℤ) : ℤ := n^2 + 3*n*d + d^2

theorem four_root_identity (n d : ℤ) :
    P4 n d ^ 2 - F4 n d = d^4 := by
  simp only [P4, F4]
  ring

def F6 (n d : ℤ) : ℤ :=
  n * (n+d) * (n+2*d) * (n+3*d) * (n+4*d) * (n+5*d)
def A6 (n d : ℤ) : ℤ :=
  16*n^3 + 120*n^2*d + 230*n*d^2 + 75*d^3
def G6 (n d : ℤ) : ℤ := 756*n^2 + 3780*n*d + 5625*d^2

theorem six_root_identity (n d : ℤ) :
    A6 n d ^ 2 - 256 * F6 n d = d^4 * G6 n d := by
  simp only [A6, F6, G6]
  ring

def C6 (n d : ℤ) : ℤ := 3*n^2 + 15*n*d + 10*d^2

/-- Cube-root approximation at the divisible length `k=6=2*3`. -/
theorem six_cube_root_identity (n d : ℤ) :
    C6 n d ^ 3 - 27*F6 n d = 4*d^4*(63*n^2+315*n*d+250*d^2) := by
  simp only [C6, F6]
  ring

/-- A finite 3-adic residue exhibits the loss of one factor of 3 in the
local sign estimate.  Hensel lifting of this residue is not formalized here. -/
theorem cube_local_precision_model :
    F6 1 3 = 58240 ∧ C6 1 3 = 138 ∧
    (55 : ℤ)^3 - F6 1 3 = 3^5*445 ∧
    C6 1 3 - 3*55 = -(3 : ℤ)^3 ∧
    ¬ ((3 : ℤ)^4 ∣ C6 1 3 - 3*55) ∧
    (3 : ℤ)^4 ∣ 3*(C6 1 3 - 3*55) := by
  norm_num [C6, F6]

theorem six_auxiliary_inequality (n d : ℤ) (hn : 0 ≤ n) (hd : 0 ≤ d) :
    4*n*G6 n d ≤ 189*A6 n d := by
  simp only [A6, G6]
  nlinarith [sq_nonneg n, sq_nonneg d, mul_nonneg hn (sq_nonneg n),
    mul_nonneg hd (sq_nonneg n), mul_nonneg hn (sq_nonneg d),
    mul_nonneg hd (sq_nonneg d)]

/-- The two odd primes of the step occur in opposite factors; the product is
not square.  This is a countermodel to weakened congruence arguments only. -/
theorem mixed_model :
    (Nat.gcd 1 15 = 1) ∧ (Nat.gcd 10324 15 = 1) ∧
    (4 : ℤ) < 25*15^2 ∧
    F6 1 15 = 105774976 ∧
    A6 1 15 - 16*10324 = 3^4*1747 ∧
    A6 1 15 + 16*10324 = 5^4*755 ∧
    ((10324 : ℤ)^2 - F6 1 15 = 16*15^4) ∧
    F6 1 15 ≠ (10324 : ℤ)^2 := by
  norm_num [F6, A6, Nat.gcd]

/-- A single odd prime on the opposite sign branch, again not a square. -/
theorem opposite_branch_model :
    (Nat.gcd 11 3 = 1) ∧ (Nat.gcd 5590 3 = 1) ∧
    (4 : ℤ)*11 < 25*3^2 ∧
    F6 11 3 = 31311280 ∧
    A6 11 3 - 16*5590 = 211 ∧
    A6 11 3 + 16*5590 = 3^4*2211 ∧
    (F6 11 3 - (5590 : ℤ)^2 = 780*3^4) ∧
    F6 11 3 ≠ (5590 : ℤ)^2 := by
  norm_num [F6, A6, Nat.gcd]

/-- A primitive mixed 2/3-adic mock with `q` exactly the floor square root.
The 5-adic valuation of the product is one, so it is not a square. -/
theorem floor_square_model :
    (Nat.gcd 1037 24 = 1) ∧ (Nat.gcd 1317374785 24 = 1) ∧
    (Nat.gcd 448 2634750018 = 2) ∧
    (4 : ℤ)*1037 < 25*24^2 ∧
    F6 1037 24 = 1735476324778701505 ∧
    A6 1037 24 = 16*1317375233 ∧
    (1317375233 : ℤ)-1317374785 = 2^6*7 ∧
    (1317375233 : ℤ)+1317374785 = 2*3^4*73*222793 ∧
    (1317374785 : ℤ)^2 < F6 1037 24 ∧
    F6 1037 24 < (1317374786 : ℤ)^2 ∧
    F6 1037 24-(1317374785 : ℤ)^2 = 2^6*3^4*120545 ∧
    F6 1037 24 % 5 = 0 ∧ F6 1037 24 % 25 ≠ 0 := by
  norm_num [F6, A6, Nat.gcd]

def F5 (n d : ℤ) : ℤ := n * (n+d) * (n+2*d) * (n+3*d) * (n+4*d)

theorem five_centered_identity (b d : ℤ) :
    (b-2*d)*(b-d)*b*(b+d)*(b+2*d) = b^5-5*b^3*d^2+4*b*d^4 := by
  ring

/-- A uniform real inequality used by the prime-length mock family. -/
theorem centered_fifth_bounds (b d : ℤ) (hd : 0 < d)
    (hb : d^2+2 < b) (hbd : 2*d < b) :
    (b-1)^5 < (b-2*d)*(b-d)*b*(b+d)*(b+2*d) ∧
      (b-2*d)*(b-d)*b*(b+d)*(b+2*d) < b^5 := by
  have hb0 : 0 < b := by nlinarith [sq_nonneg d]
  have hb1 : 0 < 2*b-1 := by nlinarith [sq_nonneg d]
  have hdiff : 0 < b^2-d^2 := by
    have hh : 0 < (b-d)*(b+d) := mul_pos (by omega) (by omega)
    nlinarith
  have hbminus : 0 < b-d^2-2 := by linarith
  have hpos1 : 0 < 5*b^3*(b-d^2-2) := by positivity
  have hnonneg : 0 ≤ 4*b*d^4 := by positivity
  have hpos2 : 0 < 10*b^2-5*b+1 := by
    have hh : 0 < 5*b*(2*b-1) := by positivity
    nlinarith
  have hfactor : 0 < 5*b^2-4*d^2 := by nlinarith [sq_pos_of_pos hb0]
  have hpos3 : 0 < b*d^2*(5*b^2-4*d^2) := by positivity
  have id1 :
      (b^5-5*b^3*d^2+4*b*d^4)-(b-1)^5 =
        5*b^3*(b-d^2-2)+4*b*d^4+(10*b^2-5*b+1) := by ring
  have id2 :
      b^5-(b^5-5*b^3*d^2+4*b*d^4) =
        b*d^2*(5*b^2-4*d^2) := by ring
  rw [five_centered_identity]
  constructor <;> linarith

/-- Centered congruence: the next two missing terms carry `d^2`. -/
theorem five_centered_congruence (b d : ℤ)
    (h : d^2 ∣ b^5-(b-1)^5) :
    d^2 ∣ F5 (b-2*d) d - (b-1)^5 := by
  have ident : F5 (b-2*d) d - (b-1)^5 =
      (b^5-(b-1)^5) + d^2*(-5*b^3+4*b*d^2) := by
    simp only [F5]
    ring
  rw [ident]
  exact dvd_add h (dvd_mul_right _ _)

/-- An exact floor fifth root, but not a fifth power, on a nontrivial
5th-root branch modulo 571. -/
theorem prime_length_model :
    (Nat.gcd 635039 571 = 1) ∧ (Nat.gcd 636180 571 = 1) ∧
    (571 : ℕ).Prime ∧
    F5 635039 571 = 104208158873076579574101707040 ∧
    (636180 : ℤ)^5 < F5 635039 571 ∧
    F5 635039 571 < (636181 : ℤ)^5 ∧
    F5 635039 571 - (636180 : ℤ)^5 = 571^2*1224602515911889440 ∧
    (106 : ℕ)^5 % 571 = 1 ∧
    (106 : ℕ)^1 % 571 ≠ 1 ∧ (106 : ℕ)^2 % 571 ≠ 1 ∧
    (106 : ℕ)^3 % 571 ≠ 1 ∧ (106 : ℕ)^4 % 571 ≠ 1 ∧
    (636180 : ℕ)%571 = (106*636181)%571 ∧ 30 ∣ (636180 : ℕ) := by
  norm_num [F5, Nat.gcd, Nat.prime_def_lt]

/-- Even the additional global consequence `q ∣ F` is insufficient for a
fifth-power mock: `q` is the exact floor root and the nonprincipal branch
holds modulo `11²`, but `q² ∤ F` and `v₅(F)=1`. -/
theorem fifth_global_support_model :
    (Nat.gcd 159 11 = 1) ∧ (Nat.gcd 180 11 = 1) ∧
    F5 159 11 = 190687351680 ∧
    (180 : ℤ)^5 < F5 159 11 ∧ F5 159 11 < (181 : ℤ)^5 ∧
    F5 159 11 - (180 : ℤ)^5 = 11^2*14302080 ∧
    (180 : ℤ) ∣ F5 159 11 ∧ ¬ ((180 : ℤ)^2 ∣ F5 159 11) ∧
    F5 159 11 % 5 = 0 ∧ F5 159 11 % 25 ≠ 0 ∧
    (3 : ℕ)^5 % 121 = 1 ∧ (3 : ℕ) % 11 ≠ 1 ∧
    (180 : ℕ) % 121 = (3*181) % 121 ∧ 30 ∣ (180 : ℕ) := by
  norm_num [F5, Nat.gcd]

#check four_root_identity
#check six_root_identity
#print axioms four_root_identity
#print axioms six_root_identity
#print axioms six_cube_root_identity
#print axioms cube_local_precision_model
#print axioms six_auxiliary_inequality
#print axioms mixed_model
#print axioms opposite_branch_model
#print axioms floor_square_model
#print axioms five_centered_identity
#print axioms centered_fifth_bounds
#print axioms five_centered_congruence
#print axioms prime_length_model
#print axioms fifth_global_support_model

end Erdos672ApproxPadic
