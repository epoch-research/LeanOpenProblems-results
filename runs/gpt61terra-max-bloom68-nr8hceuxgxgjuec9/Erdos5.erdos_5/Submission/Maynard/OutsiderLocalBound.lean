import Submission.Maynard.OutsiderDistance
import Submission.Maynard.PrimeCollisionBudget

/-!
# Pointwise bound for the outside-prime local form

The distance-restricted Selberg transform is controlled by a finite
large-prime distance budget.  Combining that estimate with the exact
positive diagonal and directed-edge expansion yields an unconditional
pointwise upper bound for the entire outside local form.  The bound retains
both the wheel-density-sensitive `B` sum and an explicit nontrivial-edge
tail.  Averaging the distance budget over reduced wheel classes remains a
separate step.
-/

open Finset
open scoped BigOperators

namespace Maynard.OutsiderLocalBound

open Maynard.MultiSieve Maynard.CoefficientSupport Maynard.IdealDiagonal
open Maynard.PrimeKernel Maynard.PrimeGWeights Maynard.PrimeInnerBounds
open Maynard.PrimeInnerSum Maynard.PrimeCollisionFactor Maynard.PrimeBWeights
open Maynard.PrimeCollisionBound Maynard.PrimeCollisionBudget
open Maynard.OutsiderLocal Maynard.OutsiderDiagonal Maynard.OutsiderEdges
open Maynard.OutsiderTransformBound Maynard.CollisionKernel
open Maynard.CollisionCoordinates Maynard.CollisionCoprime Maynard.CollisionBudget
open Maynard.CollisionBound
open GPY.DivisorHarmonic

/-- A nonzero outside transform has a retained coordinatewise multiple. -/
theorem exists_multiple_of_outsideInner_ne_zero {k : ℕ}
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ)
    (h : Fin k → ℕ) (s : ℕ) (u : Fin k → ℕ)
    (hn : outsideInner D coeff h s u ≠ 0) :
    ∃ d ∈ D, VectorDvd u d := by
  classical
  by_contra hnone
  have hz : outsideInner D coeff h s u = 0 := by
    rw [outsideInner_eq_sum]
    apply Finset.sum_eq_zero
    intro d hd
    have hnot : ¬ VectorDvd u d := fun hdiv => hnone ⟨d, hd, hdiv⟩
    simp [hnot]
  exact hn hz

/-- The outside inner transform vanishes outside the valid support. -/
theorem outsideInner_eq_zero_of_not_valid {k R W : ℕ}
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (s : ℕ)
    {u : Fin k → ℕ} (hu : u ∉ validVectors k R W) :
    outsideInner (validVectors k R W) coeff h s u = 0 := by
  by_contra hn
  obtain ⟨d, hd, hud⟩ := exists_multiple_of_outsideInner_ne_zero _ coeff h s u hn
  exact hu (valid_of_vectorDvd hd hud)

/-- One directed-edge summand for the outside local form. -/
noncomputable def outsideEdgeTerm {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (s : ℕ)
    (u : Fin k → ℕ) (z : Edge k → ℕ) : ℝ :=
  vectorG u * edgeMu z * outsideInner D coeff h s (leftRequired u z) *
    outsideInner D coeff h s (rightRequired u z)

/-- A nonzero edge summand forces both required vectors onto the valid
support. -/
theorem validRequired_of_outsideEdgeTerm_ne_zero {k R W : ℕ}
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (s : ℕ)
    (u : Fin k → ℕ) (z : Edge k → ℕ)
    (hn : outsideEdgeTerm (validVectors k R W) coeff h s u z ≠ 0) :
    ValidRequired (R := R) (W := W) u z := by
  have hl : outsideInner (validVectors k R W) coeff h s (leftRequired u z) ≠ 0 := by
    intro hz
    exact hn (by simp [outsideEdgeTerm, hz])
  have hr : outsideInner (validVectors k R W) coeff h s (rightRequired u z) ≠ 0 := by
    intro hz
    exact hn (by simp [outsideEdgeTerm, hz])
  obtain ⟨d, hd, hdiv⟩ := exists_multiple_of_outsideInner_ne_zero _ coeff h s _ hl
  obtain ⟨e, he, hediv⟩ := exists_multiple_of_outsideInner_ne_zero _ coeff h s _ hr
  exact ⟨valid_of_vectorDvd hd hdiv, valid_of_vectorDvd he hediv⟩

/-- Every edge divisor of a valid required pair is squarefree and
wheel-coprime. -/
theorem edge_squarefree_coprime_of_validRequired {k R W : ℕ}
    {u : Fin k → ℕ} {z : Edge k → ℕ} (hv : ValidRequired (R := R) (W := W) u z)
    (a : Edge k) : Squarefree (z a) ∧ Nat.Coprime W (z a) := by
  have hd := (required_components_divide u z).2.2 a |>.1
  have hprod : z a ∣ ∏ i, leftRequired u z i :=
    hd.trans (Finset.dvd_prod_of_mem (leftRequired u z) (Finset.mem_univ a.val.1))
  have hv' := mem_validVectors_iff.mp hv.1
  exact ⟨Squarefree.squarefree_of_dvd hprod hv'.2.2.1,
    Nat.Coprime.of_dvd_right hprod hv'.2.2.2⟩

/-- Complete coordinate `B` weight, with no selected coordinate. -/
noncomputable def fullBWeight {k : ℕ} (W : ℕ) (u : Fin k → ℕ) : ℝ :=
  ∏ i, BWeight W (u i)

theorem fullBWeight_nonneg {k : ℕ} (W : ℕ) (u : Fin k → ℕ) :
    0 ≤ fullBWeight W u :=
  Finset.prod_nonneg (fun i hi => BWeight_nonneg W _)

theorem fullBWeight_of_valid {k R W : ℕ} {u : Fin k → ℕ}
    (hu : u ∈ validVectors k R W) : fullBWeight W u = vectorB u := by
  have hv := mem_validVectors_iff.mp hu
  unfold fullBWeight vectorB
  apply Finset.prod_congr rfl
  intro i hi
  have hd := Finset.dvd_prod_of_mem u (Finset.mem_univ i)
  have hs := Squarefree.squarefree_of_dvd hd hv.2.2.1
  have hc := Nat.Coprime.of_dvd_right hd hv.2.2.2
  change (if Squarefree (u i) ∧ Nat.Coprime W (u i) then B (u i) else 0) = _
  rw [if_pos ⟨hs, hc⟩]

/-- The sum of complete coordinate `B` weights factors into `k` scalar
`B` sums. -/
theorem sum_fullBWeight {k W R : ℕ} :
    (∑ u ∈ boxTuples k R, fullBWeight W u) = BSum W R ^ k := by
  classical
  unfold fullBWeight boxTuples
  rw [Finset.sum_prod_piFinset]
  simp [BSum]

/-- The diagonal term is bounded by the square of the transform budget
times the full `B`-weight. -/
theorem outside_diagonal_term_le {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hy : ∀ r ∈ Y, |y r| ≤ 1)
    (h : Fin k → ℕ) (s : ℕ) (u : Fin k → ℕ) :
    vectorG u * (outsideInner (validVectors k R W) (coefficient Y y) h s u) ^ 2 ≤
      (edgeSum W R ^ k * distanceBudget W R h s) ^ 2 * fullBWeight W u := by
  let A : ℝ := edgeSum W R ^ k * distanceBudget W R h s
  have hA : 0 ≤ A := mul_nonneg (pow_nonneg (edgeSum_nonneg W R) _) (distanceBudget_nonneg W R h s)
  by_cases hu : u ∈ validVectors k R W
  · have hi : |outsideInner (validVectors k R W) (coefficient Y y) h s u| ≤ vectorB u * A := by
      simpa only [A, mul_assoc] using abs_outsideInner_coefficient_le Y y hY hy h s hu
    have hb0 : 0 ≤ vectorB u := vectorB_nonneg u
    have hb : vectorG u * vectorB u ≤ 1 := vectorG_mul_vectorB_le_one hu
    have hsq : (outsideInner (validVectors k R W) (coefficient Y y) h s u) ^ 2 ≤
        (vectorB u * A) ^ 2 := by
      have := sq_le_sq₀ (abs_nonneg (outsideInner (validVectors k R W) (coefficient Y y) h s u))
        (mul_nonneg hb0 hA)
      simpa only [sq_abs] using this.mpr hi
    rw [fullBWeight_of_valid hu]
    calc
      _ ≤ vectorG u * (vectorB u * A) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (vectorG_nonneg u)
      _ = (vectorG u * vectorB u) * (A ^ 2 * vectorB u) := by ring
      _ ≤ 1 * (A ^ 2 * vectorB u) :=
        mul_le_mul_of_nonneg_right hb (mul_nonneg (sq_nonneg A) hb0)
      _ = _ := by ring
  · rw [outsideInner_eq_zero_of_not_valid _ h s hu]
    have hnn := mul_nonneg (sq_nonneg A) (fullBWeight_nonneg W u)
    norm_num only [zero_pow, mul_zero] at ⊢
    exact hnn

/-- Summed positive diagonal bound. -/
theorem outside_diagonal_le {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hy : ∀ r ∈ Y, |y r| ≤ 1)
    (h : Fin k → ℕ) (s : ℕ) :
    (∑ u ∈ boxTuples k R, vectorG u *
      (outsideInner (validVectors k R W) (coefficient Y y) h s u) ^ 2) ≤
      (edgeSum W R ^ k * distanceBudget W R h s) ^ 2 * BSum W R ^ k := by
  calc
    _ ≤ ∑ u ∈ boxTuples k R,
        (edgeSum W R ^ k * distanceBudget W R h s) ^ 2 * fullBWeight W u := by
      apply Finset.sum_le_sum
      intro u hu
      exact outside_diagonal_term_le Y y hY hy h s u
    _ = _ := by rw [← Finset.mul_sum, sum_fullBWeight]

/-- A pointwise directed-edge summand bound, before imposing the wheel
restriction and the large-edge condition. -/
theorem abs_outsideEdgeTerm_le {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hy : ∀ r ∈ Y, |y r| ≤ 1)
    (h : Fin k → ℕ) (s : ℕ) (u : Fin k → ℕ) (z : Edge k → ℕ) :
    |outsideEdgeTerm (validVectors k R W) (coefficient Y y) h s u z| ≤
      (edgeSum W R ^ k * distanceBudget W R h s) ^ 2 * vectorB u * edgeB z ^ 2 := by
  classical
  let A : ℝ := edgeSum W R ^ k * distanceBudget W R h s
  have hA : 0 ≤ A := mul_nonneg (pow_nonneg (edgeSum_nonneg W R) _) (distanceBudget_nonneg W R h s)
  by_cases hn : outsideEdgeTerm (validVectors k R W) (coefficient Y y) h s u z = 0
  · rw [hn, abs_zero]
    exact mul_nonneg (mul_nonneg (sq_nonneg A) (vectorB_nonneg u)) (sq_nonneg _)
  · have hv := validRequired_of_outsideEdgeTerm_ne_zero (coefficient Y y) h s u z hn
    have hu := diagonal_valid_of_required hv
    have hfactor := required_vectorB_factor hv
    have hl : |outsideInner (validVectors k R W) (coefficient Y y) h s (leftRequired u z)| ≤
        vectorB (leftRequired u z) * A := by
      simpa only [A, mul_assoc] using abs_outsideInner_coefficient_le Y y hY hy h s hv.1
    have hr : |outsideInner (validVectors k R W) (coefficient Y y) h s (rightRequired u z)| ≤
        vectorB (rightRequired u z) * A := by
      simpa only [A, mul_assoc] using abs_outsideInner_coefficient_le Y y hY hy h s hv.2
    rw [hfactor.1] at hl
    rw [hfactor.2] at hr
    have hlocal : vectorG u * vectorB u ≤ 1 := vectorG_mul_vectorB_le_one hu
    have hmajor0 : 0 ≤ vectorB u * edgeB z * A :=
      mul_nonneg (mul_nonneg (vectorB_nonneg u) (edgeB_nonneg z)) hA
    calc
      _ = vectorG u * |edgeMu z| *
            |outsideInner (validVectors k R W) (coefficient Y y) h s (leftRequired u z)| *
            |outsideInner (validVectors k R W) (coefficient Y y) h s (rightRequired u z)| := by
        unfold outsideEdgeTerm
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (vectorG_nonneg u)]
      _ ≤ vectorG u * 1 * (vectorB u * edgeB z * A) * (vectorB u * edgeB z * A) := by
        gcongr
        · exact mul_nonneg (by simpa using vectorG_nonneg u) hmajor0
        · simpa using vectorG_nonneg u
        · exact vectorG_nonneg u
        · exact abs_edgeMu_le_one z
      _ = (vectorG u * vectorB u) * (A ^ 2 * vectorB u * edgeB z ^ 2) := by ring
      _ ≤ 1 * (A ^ 2 * vectorB u * edgeB z ^ 2) := by
        apply mul_le_mul_of_nonneg_right hlocal
        exact mul_nonneg (mul_nonneg (sq_nonneg A) (vectorB_nonneg u)) (sq_nonneg _)
      _ = _ := by ring

/-- The wheel-restricted edge weights agree with the unrestricted edge
factor on every nonzero outside summand. -/
theorem edgesBSquareWeight_of_outside_nonzero {k R W : ℕ}
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (s : ℕ)
    (u : Fin k → ℕ) (z : Edge k → ℕ)
    (hn : outsideEdgeTerm (validVectors k R W) coeff h s u z ≠ 0) :
    edgesBSquareWeight W z = edgeB z ^ 2 := by
  have hv := validRequired_of_outsideEdgeTerm_ne_zero coeff h s u z hn
  unfold edgesBSquareWeight edgeB
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro a ha
  have hh := edge_squarefree_coprime_of_validRequired hv a
  change (if Squarefree (z a) ∧ Nat.Coprime W (z a) then B (z a) ^ 2 else 0) = _
  rw [if_pos hh]

/-- Every nontrivial nonzero outside collision has a directed edge above
any small-prime cutoff contained in the wheel. -/
theorem exists_large_edge_of_outside_nonzero {k R W D : ℕ}
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (s : ℕ)
    (hW : ContainsSmallPrimes W D) (u : Fin k → ℕ) (z : Edge k → ℕ)
    (hz : z ≠ trivialEdges)
    (hn : outsideEdgeTerm (validVectors k R W) coeff h s u z ≠ 0) :
    ∃ a : Edge k, D < z a := by
  obtain ⟨a, ha⟩ := exists_nontrivial_edge hz
  have hv := validRequired_of_outsideEdgeTerm_ne_zero coeff h s u z hn
  have hh := edge_squarefree_coprime_of_validRequired hv a
  exact ⟨a, cutoff_lt_of_coprime_nonunit hW (Nat.pos_of_ne_zero hh.1.ne_zero) ha hh.2⟩

/-- Pointwise wheel-restricted bound with a large-edge-count factor. -/
theorem abs_outsideEdgeTerm_le_large_count {k R W D : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hy : ∀ r ∈ Y, |y r| ≤ 1)
    (hW : ContainsSmallPrimes W D) (h : Fin k → ℕ) (s : ℕ)
    (u : Fin k → ℕ) (z : Edge k → ℕ) (hz : z ≠ trivialEdges) :
    |outsideEdgeTerm (validVectors k R W) (coefficient Y y) h s u z| ≤
      (edgeSum W R ^ k * distanceBudget W R h s) ^ 2 *
        fullBWeight W u * edgesBSquareWeight W z * largeEdgeCount D z := by
  by_cases hn : outsideEdgeTerm (validVectors k R W) (coefficient Y y) h s u z = 0
  · rw [hn, abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (fullBWeight_nonneg W u))
      (edgesBSquareWeight_nonneg W z)) (largeEdgeCount_nonneg D z)
  · have hv := validRequired_of_outsideEdgeTerm_ne_zero (coefficient Y y) h s u z hn
    have hu := diagonal_valid_of_required hv
    have hbase := abs_outsideEdgeTerm_le Y y hY hy h s u z
    rw [← fullBWeight_of_valid hu,
      ← edgesBSquareWeight_of_outside_nonzero (coefficient Y y) h s u z hn] at hbase
    have hcount := one_le_largeEdgeCount
      (exists_large_edge_of_outside_nonzero (coefficient Y y) h s hW u z hz hn)
    have hnonneg : 0 ≤ (edgeSum W R ^ k * distanceBudget W R h s) ^ 2 *
        fullBWeight W u * edgesBSquareWeight W z :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (fullBWeight_nonneg W u)) (edgesBSquareWeight_nonneg W z)
    have hmul := mul_le_mul_of_nonneg_left hcount hnonneg
    exact hbase.trans (by simpa only [mul_one] using hmul)

/-- Finite absolute bound for the nontrivial outside collision tail. -/
theorem abs_outsideEdgeTail_le_budget {k R W D : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hy : ∀ r ∈ Y, |y r| ≤ 1)
    (hW : ContainsSmallPrimes W D) (h : Fin k → ℕ) (s : ℕ) :
    |outsideEdgeTail (R := R) (validVectors k R W) (coefficient Y y) h s| ≤
      (edgeSum W R ^ k * distanceBudget W R h s) ^ 2 * BSum W R ^ k *
        (Fintype.card (Edge k) : ℝ) * BSquareTail W D R *
          BSquareSum W R ^ (Fintype.card (Edge k) - 1) := by
  classical
  let A : ℝ := (edgeSum W R ^ k * distanceBudget W R h s) ^ 2
  change |∑ u ∈ boxTuples k R, ∑ z ∈ (edgeBox k R).erase trivialEdges,
      outsideEdgeTerm (validVectors k R W) (coefficient Y y) h s u z| ≤ _
  calc
    _ ≤ ∑ u ∈ boxTuples k R,
        |∑ z ∈ (edgeBox k R).erase trivialEdges,
          outsideEdgeTerm (validVectors k R W) (coefficient Y y) h s u z| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ boxTuples k R,
        ∑ z ∈ (edgeBox k R).erase trivialEdges,
          |outsideEdgeTerm (validVectors k R W) (coefficient Y y) h s u z| := by
      apply Finset.sum_le_sum
      intro u hu
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ boxTuples k R,
        ∑ z ∈ (edgeBox k R).erase trivialEdges,
          A * fullBWeight W u * edgesBSquareWeight W z * largeEdgeCount D z := by
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.sum_le_sum
      intro z hz
      exact abs_outsideEdgeTerm_le_large_count Y y hY hy hW h s u z (Finset.mem_erase.mp hz).1
    _ ≤ ∑ u ∈ boxTuples k R, ∑ z ∈ edgeBox k R,
          A * fullBWeight W u * edgesBSquareWeight W z * largeEdgeCount D z := by
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      intro z hz hnot
      exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (fullBWeight_nonneg W u))
        (edgesBSquareWeight_nonneg W z)) (largeEdgeCount_nonneg D z)
    _ = ∑ u ∈ boxTuples k R, (A * fullBWeight W u) *
        (∑ z ∈ edgeBox k R, edgesBSquareWeight W z * largeEdgeCount D z) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z hz
      ring
    _ = (∑ u ∈ boxTuples k R, A * fullBWeight W u) *
        (∑ z ∈ edgeBox k R, edgesBSquareWeight W z * largeEdgeCount D z) := by rw [Finset.sum_mul]
    _ = A * (∑ u ∈ boxTuples k R, fullBWeight W u) *
        (∑ z ∈ edgeBox k R, edgesBSquareWeight W z * largeEdgeCount D z) := by
      congr 1
      rw [Finset.mul_sum]
    _ = _ := by rw [sum_fullBWeight, sum_edgesBSquare_large_count]; ring

/-- Unconditional pointwise upper bound for the full outside local form.
The remaining problem is to average the distance budget over the reduced
wheel classes and to normalize the explicit scalar factors. -/
theorem outsiderLocalForm_le_distance_budget {k R W D : ℕ} (hR : 1 ≤ R)
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hy : ∀ r ∈ Y, |y r| ≤ 1)
    (hW : ContainsSmallPrimes W D) (h : Fin k → ℕ) (s : ℕ) :
    outsiderLocalForm (validVectors k R W) (coefficient Y y) h s ≤
      (edgeSum W R ^ k * distanceBudget W R h s) ^ 2 * BSum W R ^ k *
        (1 + (Fintype.card (Edge k) : ℝ) * BSquareTail W D R *
          BSquareSum W R ^ (Fintype.card (Edge k) - 1)) := by
  let V := validVectors k R W
  have hp : ∀ d ∈ V, ∀ i, 0 < d i := fun d hd => (mem_validVectors_iff.mp hd).1
  have hb : ∀ d ∈ V, ∀ i, d i ≤ R := by
    intro d hd i
    exact (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hd).1 i)).2
  have hs : ∀ d ∈ V, Squarefree (∏ i, d i) := fun d hd => (mem_validVectors_iff.mp hd).2.2.1
  rw [outsiderLocalForm_eq_diagonal_add_edgeTail hR V (coefficient Y y) h s hp hb hs]
  have hdiag := outside_diagonal_le Y y hY hy h s
  have htail := abs_outsideEdgeTail_le_budget Y y hY hy hW h s
  have hupper := (abs_le.mp htail).2
  calc
    _ ≤ (edgeSum W R ^ k * distanceBudget W R h s) ^ 2 * BSum W R ^ k +
      (edgeSum W R ^ k * distanceBudget W R h s) ^ 2 * BSum W R ^ k *
        (Fintype.card (Edge k) : ℝ) * BSquareTail W D R *
          BSquareSum W R ^ (Fintype.card (Edge k) - 1) := add_le_add hdiag hupper
    _ = _ := by ring

#print axioms exists_multiple_of_outsideInner_ne_zero
#print axioms outside_diagonal_le
#print axioms abs_outsideEdgeTerm_le_large_count
#print axioms abs_outsideEdgeTail_le_budget
#print axioms outsiderLocalForm_le_distance_budget

end Maynard.OutsiderLocalBound
