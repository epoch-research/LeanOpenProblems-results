import Submission.Maynard.PrimeRawInversion
import Submission.Maynard.PrimeGWeights
import Submission.Maynard.CoefficientBounds
import Submission.Maynard.PrimeSlice
import Submission.Maynard.CollisionBound

/-!
# Uniform bounds for the prime Selberg transform

The unnormalized prime-coordinate transform has a sharp-order finite bound:
its size is at most a product of local `n/φ(n)²` factors times one ordinary
reciprocal-totient sum and `k-1` square-reciprocal sums.  The proof uses
squarefree quotient vectors and a finite injective reindexing; it does not
assume positivity of `g` or divide by `g`.
-/

open Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Maynard.PrimeInnerBounds

open Maynard.CoefficientSupport Maynard.CoefficientBounds Maynard.IdealDiagonal
open Maynard.PrimeKernel Maynard.PrimeDiagonal Maynard.PrimeRawInversion
open Maynard.PrimeInversion Maynard.PrimeSlice Maynard.PrimeGWeights
open Maynard.PrimeCollisionExpansion Maynard.CollisionBudget Maynard.CollisionBound
open Maynard.TotientWeights GPY.DivisorHarmonic

/-- Product of `n/φ(n)²` over the divisor coordinates. -/
noncomputable def vectorB {k : ℕ} (u : Fin k → ℕ) : ℝ := ∏ j, B (u j)

theorem vectorB_nonneg {k : ℕ} (u : Fin k → ℕ) : 0 ≤ vectorB u :=
  Finset.prod_nonneg (fun j hj => B_nonneg _)

/-- One quotient coordinate carries a reciprocal totient, the others carry
squared reciprocal totients. -/
noncomputable def quotientWeight {k : ℕ} (W : ℕ) (i : Fin k)
    (q : Fin k → ℕ) : ℝ := by
  classical
  exact ∏ j, if j = i then harmonicWeight W (q j) else edgeWeight W (q j)

theorem quotientWeight_nonneg {k : ℕ} (W : ℕ) (i : Fin k) (q : Fin k → ℕ) :
    0 ≤ quotientWeight W i q := by
  unfold quotientWeight
  apply Finset.prod_nonneg
  intro j hj
  split_ifs <;> simp [harmonicWeight_nonneg, edgeWeight_nonneg]

/-- Coordinate quotients of a valid multiple are squarefree, coprime to
the wheel, and have the expected coprime totient factorization. -/
theorem quotient_properties {k R W : ℕ} {u r : Fin k → ℕ}
    (hu : u ∈ validVectors k R W) (hr : r ∈ validVectors k R W)
    (hur : VectorDvd u r) (j : Fin k) :
    Squarefree (r j / u j) ∧ Nat.Coprime W (r j / u j) ∧
      (r j).totient = (u j).totient * (r j / u j).totient := by
  have hr' := mem_validVectors_iff.mp hr
  have hdiv : r j / u j ∣ ∏ a, r a :=
    (Nat.div_dvd_of_dvd (hur j)).trans (Finset.dvd_prod_of_mem r (Finset.mem_univ j))
  have hmul : u j * (r j / u j) = r j := Nat.mul_div_cancel' (hur j)
  have hsq : Squarefree (r j) := Squarefree.squarefree_of_dvd
    (Finset.dvd_prod_of_mem r (Finset.mem_univ j)) hr'.2.2.1
  have hc : Nat.Coprime (u j) (r j / u j) := by
    apply Nat.coprime_of_squarefree_mul
    simpa [hmul] using hsq
  exact ⟨Squarefree.squarefree_of_dvd hdiv hr'.2.2.1,
    Nat.Coprime.of_dvd_right hdiv hr'.2.2.2, by
      calc
        (r j).totient = (u j * (r j / u j)).totient := congrArg Nat.totient hmul.symm
        _ = (u j).totient * (r j / u j).totient := Nat.totient_mul hc⟩

/-- The absolute interval kernel is controlled by its unsigned coordinate
factors. -/
theorem abs_primeIntervalKernel_le {k : ℕ} (i : Fin k) (u r : Fin k → ℕ)
    (hui : u i = 1) (hur : VectorDvd u r) :
    |primeIntervalKernel i u r| ≤
      ∏ j ∈ (Finset.univ : Finset (Fin k)).erase i,
        (u j : ℝ) / ((r j).totient : ℝ) := by
  classical
  rw [primeIntervalKernel_eq, if_pos ⟨hui, hur⟩, Finset.abs_prod]
  apply Finset.prod_le_prod
  · intro j hj
    exact abs_nonneg _
  · intro j hj
    have hμ := abs_moebius_real_le_one (r j)
    have hu0 : 0 ≤ (u j : ℝ) := Nat.cast_nonneg _
    have hφ0 : 0 ≤ ((r j).totient : ℝ) := Nat.cast_nonneg _
    rw [abs_div, abs_mul, abs_of_nonneg hu0, abs_of_nonneg hφ0]
    calc
      _ ≤ (1 * (u j : ℝ)) / ((r j).totient : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hμ hu0) hφ0
      _ = _ := by ring

/-- The quotient factors and the vector `B` factor exactly reproduce the
unsigned scalar kernel. -/
theorem quotientWeight_factor {k R W : ℕ} {u r : Fin k → ℕ}
    (hu : u ∈ validVectors k R W) (hr : r ∈ validVectors k R W)
    (hur : VectorDvd u r) (i : Fin k) (hui : u i = 1) :
    (1 / vectorPhi r) *
      (∏ j ∈ (Finset.univ : Finset (Fin k)).erase i,
        (u j : ℝ) / ((r j).totient : ℝ)) =
      vectorB u * quotientWeight W i (quotientVector u r) := by
  classical
  let S := (Finset.univ : Finset (Fin k)).erase i
  let q := quotientVector u r
  have hqi : q i = r i := by simp [q, quotientVector, hui]
  have hqiW := quotient_properties hu hr hur i
  have hscalar (j : Fin k) (hj : j ∈ S) :
      (u j : ℝ) / ((r j).totient : ℝ) ^ 2 = B (u j) * edgeWeight W (q j) := by
    have hq := quotient_properties hu hr hur j
    have hphi : ((r j).totient : ℝ) =
        ((u j).totient : ℝ) * (((r j / u j).totient : ℕ) : ℝ) := by exact_mod_cast hq.2.2
    have he : edgeWeight W (q j) = 1 / (((r j / u j).totient : ℝ) ^ 2) := by
      simp [edgeWeight, q, quotientVector, hq.1, hq.2.1]
    rw [he, hphi]
    simp only [B, mul_pow]
    ring
  have hqhi : harmonicWeight W (q i) = 1 / ((r i).totient : ℝ) := by
    rw [hqi]
    have hr' := mem_validVectors_iff.mp hr
    have hdiv := Finset.dvd_prod_of_mem r (Finset.mem_univ i)
    have hsq := Squarefree.squarefree_of_dvd hdiv hr'.2.2.1
    have hc := Nat.Coprime.of_dvd_right hdiv hr'.2.2.2
    simp [harmonicWeight, hsq, hc]
  have hphi : vectorPhi r = ((r i).totient : ℝ) *
      ∏ j ∈ S, ((r j).totient : ℝ) := by
    unfold vectorPhi
    exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
  have hB : vectorB u = ∏ j ∈ S, B (u j) := by
    unfold vectorB
    rw [← Finset.mul_prod_erase Finset.univ (fun j => B (u j)) (Finset.mem_univ i)]
    simp [hui, B_one, S]
  have hQ : quotientWeight W i q = harmonicWeight W (q i) *
      ∏ j ∈ S, edgeWeight W (q j) := by
    unfold quotientWeight
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j => if j = i then harmonicWeight W (q j) else edgeWeight W (q j))
      (Finset.mem_univ i)]
    simp only [if_true]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    simp [(Finset.mem_erase.mp hj).1]
  rw [hB, hQ, hqhi, hphi]
  calc
    _ = (1 / ((r i).totient : ℝ)) *
        ∏ j ∈ S, ((u j : ℝ) / ((r j).totient : ℝ) ^ 2) := by
      change (1 / (((r i).totient : ℝ) * ∏ j ∈ S, ((r j).totient : ℝ))) *
        (∏ j ∈ S, (u j : ℝ) / ((r j).totient : ℝ)) = _
      rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_pow]
      simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
      ring
    _ = (1 / ((r i).totient : ℝ)) *
        ∏ j ∈ S, (B (u j) * edgeWeight W (q j)) := by
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      exact hscalar j hj
    _ = _ := by rw [Finset.prod_mul_distrib]; ring

/-- A single retained summand is bounded by the vector factor and a
nonnegative quotient-vector weight. -/
theorem abs_prime_summand_le {k R W : ℕ} {u r : Fin k → ℕ}
    (hu : u ∈ validVectors k R W) (hr : r ∈ validVectors k R W)
    (hur : VectorDvd u r) (i : Fin k) (hui : u i = 1) (y : ℝ) (hy : |y| ≤ 1) :
    |(y / vectorPhi r) * primeIntervalKernel i u r| ≤
      vectorB u * quotientWeight W i (quotientVector u r) := by
  have hphi : 0 < vectorPhi r := by
    unfold vectorPhi
    apply Finset.prod_pos
    intro j hj
    exact_mod_cast (Nat.totient_pos.mpr ((mem_validVectors_iff.mp hr).1 j))
  have hk := abs_primeIntervalKernel_le i u r hui hur
  have hprod : 0 ≤ ∏ j ∈ (Finset.univ : Finset (Fin k)).erase i,
      (u j : ℝ) / ((r j).totient : ℝ) := by
    apply Finset.prod_nonneg
    intro j hj
    positivity
  calc
    _ = (|y| / vectorPhi r) * |primeIntervalKernel i u r| := by
      rw [abs_mul, abs_div, abs_of_pos hphi]
    _ ≤ (1 / vectorPhi r) *
        ∏ j ∈ (Finset.univ : Finset (Fin k)).erase i,
          (u j : ℝ) / ((r j).totient : ℝ) := by
      apply mul_le_mul
      · exact div_le_div_of_nonneg_right hy hphi.le
      · exact hk
      · exact abs_nonneg _
      · positivity
    _ = _ := quotientWeight_factor hu hr hur i hui

#print axioms quotient_properties
#print axioms abs_primeIntervalKernel_le
#print axioms quotientWeight_factor
#print axioms abs_prime_summand_le

end Maynard.PrimeInnerBounds
