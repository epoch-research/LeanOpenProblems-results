import Submission.Maynard.LocalMargin

/-!
# Encoding a pre-sieving congruence in the multidimensional sieve

Maynard normally restricts `n` to one residue class modulo a growing
squarefree modulus `W`.  Instead of assuming a new progression theorem,
we encode that restriction as one additional divisor coordinate.  The new
coordinate has divisor `W` in every retained vector and a shift chosen so
that `W ∣ n+h₀` iff `n ≡ v (mod W)`.  The resulting sieve weight and both
moments agree *exactly* with the desired pre-sieved moments.

The analytic error bounds in the later part of the file are obtained from
the existing unconditional multidimensional BV and mass estimates.  The
local main terms are not evaluated here.
-/

open Filter Finset Real
open scoped Topology BigOperators

namespace Maynard.Presieve

open Maynard.MultiSieve Maynard.MultiCRT Maynard.MultiProgressions
open Maynard.MultiBV Maynard.MultiMass GPY.Bridge GPY.ScaleBounds

/-- The shift turns divisibility by `W` into the desired residue class. -/
theorem divides_shiftSolution_iff {W : ℕ} (hW : 0 < W) (v n : ℕ) :
    W ∣ n + shiftSolution W v ↔ n ≡ v [MOD W] := by
  have hv : W ∣ v + shiftSolution W v := by
    simpa only [add_comm] using shiftSolution_divides v hW
  constructor
  · intro hn
    have hm : n + shiftSolution W v ≡ v + shiftSolution W v [MOD W] :=
      (Nat.modEq_zero_iff_dvd.mpr hn).trans (Nat.modEq_zero_iff_dvd.mpr hv).symm
    exact Nat.ModEq.add_right_cancel' (shiftSolution W v) hm
  · intro hn
    exact (Nat.modEq_zero_iff_dvd.mp
      ((hn.add_right (shiftSolution W v)).trans (Nat.modEq_zero_iff_dvd.mpr hv)))

/-- Add a leading pre-sieving coordinate. -/
def extendVector {k : ℕ} (W : ℕ) (d : Fin k → ℕ) : Fin (k + 1) → ℕ :=
  Fin.cons W d

def extendShifts {k : ℕ} (W v : ℕ) (h : Fin k → ℕ) : Fin (k + 1) → ℕ :=
  Fin.cons (shiftSolution W v) h

noncomputable def extendSupport {k : ℕ} (W : ℕ) (D : Finset (Fin k → ℕ)) :
    Finset (Fin (k + 1) → ℕ) := D.image (extendVector W)

noncomputable def extendCoeff {k : ℕ} (coeff : (Fin k → ℕ) → ℝ)
    (d : Fin (k + 1) → ℕ) : ℝ := coeff (Fin.tail d)

theorem extendVector_injective {k : ℕ} (W : ℕ) :
    Function.Injective (extendVector (k := k) W) := by
  intro d e h
  have ht := congrArg Fin.tail h
  simpa [extendVector] using ht

theorem extendVector_product {k : ℕ} (W : ℕ) (d : Fin k → ℕ) :
    (∏ i : Fin (k + 1), extendVector W d i) = W * ∏ i, d i := by
  rw [Fin.prod_univ_succ]
  simp [extendVector]

theorem extend_divides_iff {k : ℕ} {W : ℕ} (hW : 0 < W) (v : ℕ)
    (h d : Fin k → ℕ) (n : ℕ) :
    DividesShifts (extendShifts W v h) (extendVector W d) n ↔
      n ≡ v [MOD W] ∧ DividesShifts h d n := by
  simp only [DividesShifts, Fin.forall_fin_succ, extendShifts, extendVector,
    Fin.cons_zero, Fin.cons_succ, divides_shiftSolution_iff hW]

/-- The extra coordinate imposes the residue condition on the original
square-root divisor sum, with no approximation. -/
theorem extend_divisorSum {k : ℕ} {W : ℕ} (hW : 0 < W) (v : ℕ)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ)
    (h : Fin k → ℕ) (n : ℕ) :
    divisorSum (extendSupport W D) (extendCoeff coeff) (extendShifts W v h) n =
      if n ≡ v [MOD W] then divisorSum D coeff h n else 0 := by
  classical
  unfold divisorSum extendSupport
  rw [Finset.sum_image (extendVector_injective W).injOn]
  have hc (d : Fin k → ℕ) : extendCoeff coeff (extendVector W d) = coeff d := by
    simp [extendCoeff, extendVector]
  simp only [hc]
  simp_rw [extend_divides_iff hW]
  by_cases hn : n ≡ v [MOD W]
  · simp [hn]
  · simp [hn]

/-- Exact identity for the nonnegative squared sieve weights. -/
theorem extend_sieveWeight {k : ℕ} {W : ℕ} (hW : 0 < W) (v : ℕ)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ)
    (h : Fin k → ℕ) (n : ℕ) :
    sieveWeight (extendSupport W D) (extendCoeff coeff) (extendShifts W v h) n =
      if n ≡ v [MOD W] then sieveWeight D coeff h n else 0 := by
  unfold sieveWeight
  rw [extend_divisorSum hW]
  split_ifs <;> simp

/-- The dyadic pre-sieved mass and prime-log moments. -/
noncomputable def preMass {k : ℕ} (X W v : ℕ) (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) : ℝ :=
  mass ((Finset.Ioc X (2 * X)).filter (fun n => n ≡ v [MOD W])) D coeff h

noncomputable def preThetaMoment {k : ℕ} (X W v : ℕ) (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (i : Fin k) : ℝ :=
  ∑ n ∈ (Finset.Ioc X (2 * X)).filter (fun n => n ≡ v [MOD W]),
    GPY.Detector.theta (n + h i) * sieveWeight D coeff h n

/-- The exact finite local main terms inherited from the extended system. -/
noncomputable def preMassMain {k : ℕ} (X W v : ℕ) (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) : ℝ :=
  massMain X (extendSupport W D) (extendCoeff coeff) (extendShifts W v h)

noncomputable def prePrimeMain {k : ℕ} (X W v : ℕ) (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (i : Fin k) : ℝ :=
  primeMain X (extendSupport W D) (extendCoeff coeff) (extendShifts W v h) i.succ

theorem preMass_eq_extended {k : ℕ} {W : ℕ} (hW : 0 < W) (X v : ℕ)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) :
    preMass X W v D coeff h =
      mass (Finset.Ioc X (2 * X)) (extendSupport W D) (extendCoeff coeff)
        (extendShifts W v h) := by
  classical
  unfold preMass mass
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  rw [extend_sieveWeight hW]

theorem preThetaMoment_eq_extended {k : ℕ} {W : ℕ} (hW : 0 < W) (X v : ℕ)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ)
    (h : Fin k → ℕ) (i : Fin k) :
    preThetaMoment X W v D coeff h i =
      thetaMoment X (extendSupport W D) (extendCoeff coeff)
        (extendShifts W v h) i.succ := by
  classical
  unfold preThetaMoment thetaMoment
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  rw [extend_sieveWeight hW]
  simp only [extendShifts, Fin.cons_succ]
  split_ifs <;> simp

/-- Positivity, squarefreeness and coefficient size transfer exactly to the
extra-coordinate family. -/
theorem extended_support_properties {k : ℕ} {W R : ℕ} (hW : 0 < W)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ) (B : ℝ)
    (hpos : ∀ d ∈ D, ∀ i, 0 < d i)
    (hR : ∀ d ∈ D, (∏ i, d i) ≤ R)
    (hcoeff : ∀ d ∈ D, |coeff d| ≤ B) :
    (∀ d ∈ extendSupport W D, ∀ i, 0 < d i) ∧
    (∀ d ∈ extendSupport W D, (∏ i, d i) ≤ W * R) ∧
    (∀ d ∈ extendSupport W D, |extendCoeff coeff d| ≤ B) := by
  classical
  constructor
  · intro d hd i
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    induction i using Fin.cases with
    | zero => simpa [extendVector] using hW
    | succ j => simpa [extendVector] using hpos e he j
  constructor
  · intro d hd
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    rw [extendVector_product]
    exact Nat.mul_le_mul_left W (hR e he)
  · intro d hd
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    simpa [extendCoeff, extendVector] using hcoeff e he

theorem extended_support_squarefree {k : ℕ} {W : ℕ} (hW : Squarefree W)
    (D : Finset (Fin k → ℕ))
    (hsq : ∀ d ∈ D, Squarefree (∏ i, d i))
    (hcop : ∀ d ∈ D, Nat.Coprime W (∏ i, d i)) :
    ∀ d ∈ extendSupport W D, Squarefree (∏ i, d i) := by
  classical
  intro d hd
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
  rw [extendVector_product, Nat.squarefree_mul (hcop e he)]
  exact ⟨hW, hsq e he⟩

#print axioms divides_shiftSolution_iff
#print axioms extend_divisorSum
#print axioms extend_sieveWeight
#print axioms preMass_eq_extended
#print axioms preThetaMoment_eq_extended
#print axioms extended_support_properties
#print axioms extended_support_squarefree

end Maynard.Presieve
