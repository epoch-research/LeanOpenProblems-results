import Submission.Maynard.HarmonicMultiples

/-!
# Pairwise collisions in independent divisor samples

For two distinct coordinates, the scalar weight of vectors whose two
entries are divisible by the same positive integer `d` is bounded by
`edgeWeight W d * harmonicSum W R ^ k`.  This exact finite estimate is the
building block for removing shared prime factors from independent logarithmic
box sums.
-/

open Finset Real Classical
open scoped BigOperators

namespace Maynard.IndependentPairCollision

open Maynard.CollisionBudget Maynard.HarmonicMultiples GPY.DivisorHarmonic

/-- Weight of independent box vectors whose two specified coordinates are
both multiples of `d`. -/
noncomputable def pairMultipleMass {k : ℕ} (W R d : ℕ) (i j : Fin k) : ℝ :=
  ∑ u ∈ boxTuples k R,
    if d ∣ u i ∧ d ∣ u j then vectorHarmonicWeight W u else 0

/-- Exact product factorization for a pair of distinct coordinates. -/
theorem pairMultipleMass_eq {k W R d : ℕ} (i j : Fin k) (hji : j ≠ i) :
    pairMultipleMass W R d i j =
      harmonicMultiples W R d ^ 2 * harmonicSum W R ^ (k - 2) := by
  let f : Fin k → ℕ → ℝ := fun a n =>
    if a = i then (if d ∣ n then harmonicWeight W n else 0)
    else if a = j then (if d ∣ n then harmonicWeight W n else 0)
    else harmonicWeight W n
  have hpoint (u : Fin k → ℕ) :
      (if d ∣ u i ∧ d ∣ u j then vectorHarmonicWeight W u else 0) =
        ∏ a : Fin k, f a (u a) := by
    by_cases hi : d ∣ u i <;> by_cases hj : d ∣ u j
    · simp only [hi, hj, and_self, if_true]
      unfold vectorHarmonicWeight
      apply Finset.prod_congr rfl
      intro a ha
      dsimp [f]
      by_cases hai : a = i <;> by_cases haj : a = j <;> simp_all
    · simp only [hi, hj, and_false, if_false]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [f, hji, hj]
    · simp only [hi, hj, false_and, if_false]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [f, hi]
    · simp only [hi, hj, false_and, if_false]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [f, hi]
  unfold pairMultipleMass
  calc
    _ = ∑ u ∈ boxTuples k R, ∏ a : Fin k, f a (u a) := by
      apply Finset.sum_congr rfl
      intro u hu
      exact hpoint u
    _ = ∏ a : Fin k, ∑ n ∈ Finset.Icc 1 R, f a n := by
      unfold boxTuples
      exact Finset.sum_prod_piFinset (Finset.Icc 1 R) f
    _ = harmonicMultiples W R d ^ 2 * harmonicSum W R ^ (k - 2) := by
      let S := (Finset.univ : Finset (Fin k)).erase i
      have hjS : j ∈ S := by simp [S, hji]
      rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
        (fun a => ∑ n ∈ Finset.Icc 1 R, f a n) (Finset.mem_univ i)]
      have hi : (∑ n ∈ Finset.Icc 1 R, f i n) = harmonicMultiples W R d := by
        simp [f, harmonicMultiples]
      rw [hi]
      change harmonicMultiples W R d * (∏ a ∈ S, ∑ n ∈ Finset.Icc 1 R, f a n) = _
      rw [← Finset.mul_prod_erase S (fun a => ∑ n ∈ Finset.Icc 1 R, f a n) hjS]
      have hj : (∑ n ∈ Finset.Icc 1 R, f j n) = harmonicMultiples W R d := by
        simp [f, hji, harmonicMultiples]
      rw [hj]
      have hp : (∏ a ∈ S.erase j, ∑ n ∈ Finset.Icc 1 R, f a n) =
          harmonicSum W R ^ (k - 2) := by
        calc
          _ = ∏ _a ∈ S.erase j, harmonicSum W R := by
            apply Finset.prod_congr rfl
            intro a ha
            have haj : a ≠ j := (Finset.mem_erase.mp ha).1
            have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
            simp [f, hai, haj, harmonicSum]
          _ = _ := by
            simp only [Finset.prod_const, Finset.card_erase_of_mem hjS, S,
              Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
            congr 1
      rw [hp]
      ring

/-- Uniform pair-collision bound, with no assumption on the wheel. -/
theorem pairMultipleMass_le {k W R d : ℕ} (hd : 0 < d)
    (i j : Fin k) (hji : j ≠ i) :
    pairMultipleMass W R d i j ≤ edgeWeight W d * harmonicSum W R ^ k := by
  rw [pairMultipleMass_eq i j hji]
  have hM := harmonicMultiples_le (W := W) (R := R) hd
  have hM0 := harmonicMultiples_nonneg W R d
  have hH0 := harmonicSum_nonneg W R
  have hwd0 := harmonicWeight_nonneg W d
  have hp := pow_le_pow_left₀ hM0 hM 2
  have hprod := mul_le_mul_of_nonneg_right hp (pow_nonneg hH0 (k - 2))
  have hv : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
  have hk : 2 ≤ k := by have := i.isLt; have := j.isLt; omega
  calc
    _ ≤ (harmonicWeight W d * harmonicSum W R) ^ 2 * harmonicSum W R ^ (k - 2) := hprod
    _ = harmonicWeight W d ^ 2 * harmonicSum W R ^ k := by
      rw [mul_pow, mul_assoc, ← pow_add]
      congr 2
      omega
    _ = _ := by rw [harmonicWeight_sq_eq_edgeWeight]

#print axioms pairMultipleMass_eq
#print axioms pairMultipleMass_le

end Maynard.IndependentPairCollision
