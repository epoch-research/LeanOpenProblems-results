import Submission.Maynard.CollisionBound

/-!
# Finite collision-tail budget

For a pre-sieve modulus divisible by every prime up to a cutoff `D₀`, a
nonzero nontrivial collision term has an edge divisor larger than `D₀`.
The absolute tail is bounded by a product of one-dimensional reciprocal-
totient sums and a square-reciprocal-totient tail.  This is a finite,
unconditional inequality; asymptotic estimates for those sums are separate.
-/

open Finset
open scoped BigOperators

namespace Maynard.CollisionBudget

open Maynard.CoefficientSupport Maynard.IdealDiagonal Maynard.CollisionKernel
open Maynard.CollisionCoordinates Maynard.CollisionTail Maynard.CollisionCoprime
open Maynard.SeparatedForms
open Maynard.CollisionBound GPY.DivisorHarmonic

/-- The wheel contains every prime up to the indicated cutoff. -/
def ContainsSmallPrimes (W D : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ D → p ∣ W

theorem primorial_contains_small_primes (D : ℕ) : ContainsSmallPrimes (primorial D) D := by
  intro p hp hpd
  exact hp.dvd_primorial_iff.mpr hpd

/-- A positive nonunit coprime to the wheel exceeds the wheel's prime cutoff. -/
theorem cutoff_lt_of_coprime_nonunit {W D n : ℕ}
    (hW : ContainsSmallPrimes W D) (hn : 0 < n) (hne : n ≠ 1)
    (hcop : Nat.Coprime W n) : D < n := by
  by_contra hnot
  have hnD : n ≤ D := Nat.le_of_not_gt hnot
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hne
  have hpD : p ≤ D := (Nat.le_of_dvd hn hpn).trans hnD
  have hpW := hW p hp hpD
  have hp1 := Nat.eq_one_of_dvd_coprimes hcop hpW hpn
  exact hp.ne_one hp1

/-- Any nontrivial directed-edge vector has a coordinate different from 1. -/
theorem exists_nontrivial_edge {k : ℕ} {s : Edge k → ℕ}
    (hs : s ≠ trivialEdges) : ∃ a : Edge k, s a ≠ 1 := by
  by_contra h
  push_neg at h
  apply hs
  funext a
  exact h a

/-- A nonzero nontrivial collision term contains an edge divisor above the
pre-sieve prime cutoff. -/
theorem exists_large_edge_of_nonzero {k R W D : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hW : ContainsSmallPrimes W D)
    (u : Fin k → ℕ) (s : Edge k → ℕ)
    (hs : s ≠ trivialEdges) (hn : yEdgeTerm Y y u s ≠ 0) :
    ∃ a : Edge k, D < s a := by
  obtain ⟨a, ha⟩ := exists_nontrivial_edge hs
  obtain ⟨hsq, hcop⟩ := edge_squarefree_coprime_of_nonzero Y y hY u s hn a
  exact ⟨a, cutoff_lt_of_coprime_nonunit hW (Nat.pos_of_ne_zero hsq.ne_zero) ha hcop⟩

/-- The squarefree reciprocal-totient weight, restricted to integers
coprime to `W`. -/
noncomputable def harmonicWeight (W n : ℕ) : ℝ := by
  classical
  exact if Squarefree n ∧ Nat.Coprime W n then 1 / (n.totient : ℝ) else 0

/-- The squared reciprocal-totient edge weight. -/
noncomputable def edgeWeight (W n : ℕ) : ℝ := by
  classical
  exact if Squarefree n ∧ Nat.Coprime W n then 1 / (n.totient : ℝ) ^ 2 else 0

theorem harmonicWeight_nonneg (W n : ℕ) : 0 ≤ harmonicWeight W n := by
  unfold harmonicWeight
  split_ifs <;> positivity

theorem edgeWeight_nonneg (W n : ℕ) : 0 ≤ edgeWeight W n := by
  unfold edgeWeight
  split_ifs <;> positivity

theorem edgeWeight_one (W : ℕ) : edgeWeight W 1 = 1 := by
  simp [edgeWeight, squarefree_one, Nat.coprime_one_right]

/-- Ordinary one-dimensional harmonic factor for the collision budget. -/
noncomputable def harmonicSum (W R : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 R, harmonicWeight W n

/-- One-dimensional total edge factor. -/
noncomputable def edgeSum (W R : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 R, edgeWeight W n

/-- One-dimensional large-edge tail. -/
noncomputable def edgeTail (W D R : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 R, if D < n then edgeWeight W n else 0

theorem harmonicSum_nonneg (W R : ℕ) : 0 ≤ harmonicSum W R :=
  Finset.sum_nonneg (fun n hn => harmonicWeight_nonneg W n)

theorem edgeSum_nonneg (W R : ℕ) : 0 ≤ edgeSum W R :=
  Finset.sum_nonneg (fun n hn => edgeWeight_nonneg W n)

theorem edgeTail_nonneg (W D R : ℕ) : 0 ≤ edgeTail W D R := by
  unfold edgeTail
  apply Finset.sum_nonneg
  intro n hn
  split_ifs <;> simp [edgeWeight_nonneg]

theorem one_le_edgeSum {W R : ℕ} (hR : 1 ≤ R) : 1 ≤ edgeSum W R := by
  have h1 : 1 ∈ Finset.Icc 1 R := Finset.mem_Icc.mpr ⟨le_rfl, hR⟩
  have hh := Finset.single_le_sum (fun n hn => edgeWeight_nonneg W n) h1
  simpa [edgeSum, edgeWeight_one] using hh

/-- Coordinate products of the one-dimensional harmonic weight. -/
noncomputable def vectorHarmonicWeight {k : ℕ} (W : ℕ) (u : Fin k → ℕ) : ℝ :=
  ∏ i, harmonicWeight W (u i)

/-- Product of the one-dimensional edge weights. -/
noncomputable def edgesWeight {k : ℕ} (W : ℕ) (s : Edge k → ℕ) : ℝ :=
  ∏ a, edgeWeight W (s a)

/-- Number (as a real) of directed edges above the cutoff. -/
noncomputable def largeEdgeCount {k : ℕ} (D : ℕ) (s : Edge k → ℕ) : ℝ :=
  ∑ a : Edge k, if D < s a then 1 else 0

theorem vectorHarmonicWeight_nonneg {k : ℕ} (W : ℕ) (u : Fin k → ℕ) :
    0 ≤ vectorHarmonicWeight W u :=
  Finset.prod_nonneg (fun i hi => harmonicWeight_nonneg W (u i))

theorem edgesWeight_nonneg {k : ℕ} (W : ℕ) (s : Edge k → ℕ) :
    0 ≤ edgesWeight W s :=
  Finset.prod_nonneg (fun a ha => edgeWeight_nonneg W (s a))

theorem largeEdgeCount_nonneg {k : ℕ} (D : ℕ) (s : Edge k → ℕ) :
    0 ≤ largeEdgeCount D s := by
  unfold largeEdgeCount
  apply Finset.sum_nonneg
  intro a ha
  split_ifs <;> norm_num

theorem one_le_largeEdgeCount {k : ℕ} {D : ℕ} {s : Edge k → ℕ}
    (h : ∃ a, D < s a) : 1 ≤ largeEdgeCount D s := by
  obtain ⟨a, ha⟩ := h
  unfold largeEdgeCount
  have hb := Finset.single_le_sum (s := (Finset.univ : Finset (Edge k)))
    (f := fun b : Edge k => if D < s b then (1 : ℝ) else 0)
    (fun b hb => by split_ifs <;> norm_num) (Finset.mem_univ a)
  simpa [ha] using hb

/-- On valid vectors the product of scalar harmonic weights is exactly the
reciprocal vector totient. -/
theorem vectorHarmonicWeight_of_valid {k R W : ℕ} {u : Fin k → ℕ}
    (hu : u ∈ validVectors k R W) : vectorHarmonicWeight W u = 1 / vectorPhi u := by
  classical
  have hv := mem_validVectors_iff.mp hu
  unfold vectorHarmonicWeight vectorPhi
  calc
    _ = ∏ i : Fin k, 1 / ((u i).totient : ℝ) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hd := Finset.dvd_prod_of_mem u (Finset.mem_univ i)
      have hsq : Squarefree (u i) := Squarefree.squarefree_of_dvd hd hv.2.2.1
      have hc : Nat.Coprime W (u i) := Nat.Coprime.of_dvd_right hd hv.2.2.2
      simp [harmonicWeight, hsq, hc]
    _ = _ := by rw [Finset.prod_div_distrib]; simp

/-- On a nonzero edge term the product of edge weights is exactly the
reciprocal-square product in the pointwise majorant. -/
theorem edgesWeight_of_nonzero {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (u : Fin k → ℕ) (s : Edge k → ℕ)
    (hn : yEdgeTerm Y y u s ≠ 0) :
    edgesWeight W s = ∏ a : Edge k, 1 / (((s a).totient : ℝ) ^ 2) := by
  unfold edgesWeight
  apply Finset.prod_congr rfl
  intro a ha
  have h := edge_squarefree_coprime_of_nonzero Y y hY u s hn a
  simp [edgeWeight, h.1, h.2]

/-- Pointwise large-edge majorant for every nontrivial term. -/
theorem abs_yEdgeTerm_le_large_count {k R W D : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hy : ∀ r ∈ Y, |y r| ≤ 1)
    (hW : ContainsSmallPrimes W D) (u : Fin k → ℕ) (s : Edge k → ℕ)
    (hs : s ≠ trivialEdges) :
    |yEdgeTerm Y y u s| ≤
      vectorHarmonicWeight W u * edgesWeight W s * largeEdgeCount D s := by
  by_cases hn : yEdgeTerm Y y u s = 0
  · rw [hn, abs_zero]
    exact mul_nonneg (mul_nonneg (vectorHarmonicWeight_nonneg W u) (edgesWeight_nonneg W s))
      (largeEdgeCount_nonneg D s)
  · have hsupport := yEdgeTerm_support Y y u s hn
    have hv : ValidRequired (R := R) (W := W) u s := ⟨hY hsupport.1, hY hsupport.2⟩
    have hu := diagonal_valid_of_required hv
    have hbase := abs_yEdgeTerm_le Y y hY hy u s
    rw [← vectorHarmonicWeight_of_valid hu, ← edgesWeight_of_nonzero Y y hY u s hn] at hbase
    have hcount := one_le_largeEdgeCount (exists_large_edge_of_nonzero Y y hY hW u s hs hn)
    have hmul := mul_le_mul_of_nonneg_left hcount
      (mul_nonneg (vectorHarmonicWeight_nonneg W u) (edgesWeight_nonneg W s))
    nlinarith

/-- The full positive box factorizes into a power of the scalar harmonic sum. -/
theorem sum_vectorHarmonicWeight (k W R : ℕ) :
    (∑ u ∈ boxTuples k R, vectorHarmonicWeight W u) = (harmonicSum W R) ^ k := by
  unfold vectorHarmonicWeight boxTuples harmonicSum
  rw [Finset.sum_prod_piFinset]
  simp [Finset.prod_const]

/-- The edge box with one distinguished large coordinate factors into one
tail and the unrestricted edge factors. -/
theorem sum_edgesWeight_one_large {k W D R : ℕ} (a : Edge k) :
    (∑ s ∈ edgeBox k R, edgesWeight W s * (if D < s a then (1 : ℝ) else 0)) =
      edgeTail W D R * edgeSum W R ^ (Fintype.card (Edge k) - 1) := by
  classical
  let f : Edge k → ℕ → ℝ := fun b t =>
    if b = a then (if D < t then edgeWeight W t else 0) else edgeWeight W t
  have hpoint (s : Edge k → ℕ) :
      edgesWeight W s * (if D < s a then (1 : ℝ) else 0) = ∏ b : Edge k, f b (s b) := by
    by_cases h : D < s a
    · simp only [h, if_true, mul_one]
      unfold edgesWeight
      apply Finset.prod_congr rfl
      intro b hb
      dsimp [f]
      by_cases hba : b = a
      · subst b
        simp [h]
      · simp [hba]
    · simp only [h, if_false, mul_zero]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ a)
      simp [f, h]
  calc
    _ = ∑ s ∈ edgeBox k R, ∏ b : Edge k, f b (s b) := by
      apply Finset.sum_congr rfl
      intro s hs
      exact hpoint s
    _ = ∏ b : Edge k, ∑ t ∈ Finset.Icc 1 R, f b t := by
      unfold edgeBox
      exact Finset.sum_prod_piFinset (Finset.Icc 1 R) f
    _ = edgeTail W D R * edgeSum W R ^ (Fintype.card (Edge k) - 1) := by
      rw [← Finset.mul_prod_erase (Finset.univ : Finset (Edge k))
        (fun b => ∑ t ∈ Finset.Icc 1 R, f b t) (Finset.mem_univ a)]
      have ha : (∑ t ∈ Finset.Icc 1 R, f a t) = edgeTail W D R := by
        simp [f, edgeTail]
      rw [ha]
      congr 1
      calc
        _ = ∏ _b ∈ (Finset.univ : Finset (Edge k)).erase a, edgeSum W R := by
          apply Finset.prod_congr rfl
          intro b hb
          have hba : b ≠ a := (Finset.mem_erase.mp hb).1
          simp [f, hba, edgeSum]
        _ = _ := by simp [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ a)]

/-- Summing over all choices of a large edge costs the number of directed
edges. -/
theorem sum_edgesWeight_large_count (k W D R : ℕ) :
    (∑ s ∈ edgeBox k R, edgesWeight W s * largeEdgeCount D s) =
      (Fintype.card (Edge k) : ℝ) * edgeTail W D R *
        edgeSum W R ^ (Fintype.card (Edge k) - 1) := by
  unfold largeEdgeCount
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [sum_edgesWeight_one_large]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- Unconditional finite bound for the signed nontrivial collision tail.
The right side has a single large-edge tail and `|Edge k|` choices for that
edge; no asymptotic assertion is hidden in this statement. -/
theorem abs_collisionTail_le_budget {k R W D : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hy : ∀ r ∈ Y, |y r| ≤ 1)
    (hW : ContainsSmallPrimes W D) :
    |dualCollisionTail (R := R) (validVectors k R W) (coefficient Y y)| ≤
      (harmonicSum W R) ^ k * (Fintype.card (Edge k) : ℝ) * edgeTail W D R *
        edgeSum W R ^ (Fintype.card (Edge k) - 1) := by
  classical
  rw [coefficient_collisionTail_eq Y y hY]
  calc
    _ ≤ ∑ u ∈ boxTuples k R,
        |∑ s ∈ (edgeBox k R).erase trivialEdges, yEdgeTerm Y y u s| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ boxTuples k R,
        ∑ s ∈ (edgeBox k R).erase trivialEdges, |yEdgeTerm Y y u s| := by
      apply Finset.sum_le_sum
      intro u hu
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ boxTuples k R,
        ∑ s ∈ (edgeBox k R).erase trivialEdges,
          vectorHarmonicWeight W u * edgesWeight W s * largeEdgeCount D s := by
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.sum_le_sum
      intro s hs
      exact abs_yEdgeTerm_le_large_count Y y hY hy hW u s (Finset.mem_erase.mp hs).1
    _ ≤ ∑ u ∈ boxTuples k R, ∑ s ∈ edgeBox k R,
          vectorHarmonicWeight W u * edgesWeight W s * largeEdgeCount D s := by
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      intro s hs hnot
      exact mul_nonneg (mul_nonneg (vectorHarmonicWeight_nonneg W u) (edgesWeight_nonneg W s))
        (largeEdgeCount_nonneg D s)
    _ = (∑ u ∈ boxTuples k R, vectorHarmonicWeight W u) *
        (∑ s ∈ edgeBox k R, edgesWeight W s * largeEdgeCount D s) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      ring
    _ = _ := by rw [sum_vectorHarmonicWeight, sum_edgesWeight_large_count]; ring

/-- A quantitative finite comparison of the true separated mass form and
its exact `y` diagonal. -/
theorem abs_massForm_sub_diagonal_le_budget {k R W D : ℕ} (hR : 1 ≤ R)
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hy : ∀ r ∈ Y, |y r| ≤ 1)
    (hW : ContainsSmallPrimes W D) :
    |massForm (validVectors k R W) (coefficient Y y) -
      ∑ u ∈ Y, (y u) ^ 2 / vectorPhi u| ≤
      (harmonicSum W R) ^ k * (Fintype.card (Edge k) : ℝ) * edgeTail W D R *
        edgeSum W R ^ (Fintype.card (Edge k) - 1) := by
  have hidentity := coefficient_massForm_eq_diagonal_add_tail hR Y y hY
  have htail := abs_collisionTail_le_budget Y y hY hy hW
  rw [coefficient_collisionTail_eq Y y hY] at htail
  rw [hidentity]
  simpa using htail

#print axioms abs_collisionTail_le_budget
#print axioms abs_massForm_sub_diagonal_le_budget
#print axioms sum_edgesWeight_one_large
#print axioms sum_edgesWeight_large_count
#print axioms cutoff_lt_of_coprime_nonunit
#print axioms exists_large_edge_of_nonzero
#print axioms abs_yEdgeTerm_le_large_count
#print axioms sum_vectorHarmonicWeight

end Maynard.CollisionBudget
