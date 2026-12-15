import Submission.GKPCarry.ModularPrefix
import Mathlib

/-!
# Finite modular certificates for sparse ternary exponents

These computations check only finite residue tables; the symbolic reduction
from unbounded exponents is proved separately. No native evaluator or oracle
is used: `decide` builds proof terms checked by the Lean kernel.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace Erdos406SparseCertificates

/-- Index 0 is a zero summand, and index `i+1` represents `3^i`. -/
def atom (i : ℕ) : ℕ := if i=0 then 0 else 3^(i-1)

/-- A boolean version of the ternary digit restriction. -/
def good (n : ℕ) : Bool := (Nat.digits 3 n).all (fun d => d ≤ 1)

/-- Finite-prefix test using kernel-verified binary modular exponentiation. -/
def passing (v a q R : ℕ) : Bool :=
  good (GKPCarry.powMod 4 (a + 3^v*(1+3*q)) (3^(v+1+R)))

/-- For v=1,...,13 and any two sparse q digits below position 20,
    the first `v+22` digits of the power already contain a 2. -/
def lowV (v : ℕ) : Bool :=
  (List.range 21).all fun i => (List.range 21).all fun j =>
    !passing v 0 (atom i + atom j) 21

theorem lowV_1 : lowV 1 = true := by decide
theorem lowV_2 : lowV 2 = true := by decide
theorem lowV_3 : lowV 3 = true := by decide
theorem lowV_4 : lowV 4 = true := by decide
theorem lowV_5 : lowV 5 = true := by decide
theorem lowV_6 : lowV 6 = true := by decide
theorem lowV_7 : lowV 7 = true := by decide
theorem lowV_8 : lowV 8 = true := by decide
theorem lowV_9 : lowV 9 = true := by decide
theorem lowV_10 : lowV 10 = true := by decide
theorem lowV_11 : lowV 11 = true := by decide
theorem lowV_12 : lowV 12 = true := by decide
theorem lowV_13 : lowV 13 = true := by decide

/-- For the branch starting at exponent 1, v=2,...,6 and one further
    sparse q digit are settled by a 12-digit normalized prefix. -/
def lowShift (v : ℕ) : Bool :=
  (List.range 12).all fun i => !passing v 1 (atom i) 12

theorem lowShift_2 : lowShift 2 = true := by decide
theorem lowShift_3 : lowShift 3 = true := by decide
theorem lowShift_4 : lowShift 4 = true := by decide
theorem lowShift_5 : lowShift 5 = true := by decide
theorem lowShift_6 : lowShift 6 = true := by decide

/-- Stable normalized quotient certificates, for arbitrarily large v. -/
def highV : Bool :=
  (List.range 15).all fun i => (List.range 15).all fun j =>
    !good ((5769970 * (1+3*(atom i+atom j))) % 3^15)

def highShift : Bool :=
  (List.range 8).all fun i =>
    !good ((4 * 2851 * (1+3*atom i)) % 3^8)

theorem highV_checked : highV = true := by decide
theorem highShift_checked : highShift = true := by decide

/-- Stable normalized quotients of `(4^(3^v)-1)/3^(v+1)` at v=14 and v=7. -/
theorem normalized_modulus_15 :
    GKPCarry.powMod 4 (3^14) (3^30) / 3^15 = 5769970 := by decide

theorem normalized_modulus_8 :
    GKPCarry.powMod 4 (3^7) (3^16) / 3^8 = 2851 := by decide

#print axioms lowV_13
#print axioms lowShift_6
#print axioms highV_checked
#print axioms highShift_checked
#print axioms normalized_modulus_15
#print axioms normalized_modulus_8
end Erdos406SparseCertificates
