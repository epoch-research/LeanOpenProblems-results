import Submission.GPY.CollisionAverage
import Submission.GPY.ScaleBounds

/-!
# Uniform mean-square bound for the collision tail

For each fixed tuple size, the mean square of `collisionMajorant - 1` over
GPY window subsets is bounded by a squarefree `m⁻²` tail plus a logarithmic
finite-box error.  Both bounds are elementary and independent of any prime
distribution hypothesis.
-/

open Filter Real Finset
open scoped Topology BigOperators

namespace GPY.CollisionSubsetAverage

open GPY.SingularBoxes GPY.SingularDistinct GPY.SubsetCounting GPY.SingularSubsets
open GPY.SingularCollision GPY.CollisionProduct GPY.CollisionPowers GPY.CollisionDivisors
open GPY.CollisionCounting GPY.CollisionAverage GPY.DivisorSquareTail GPY.ScaleBounds

/-- For an injective tuple, an ordered pair sum over its translated set is
exactly the ordered coordinate-pair sum. -/
theorem sum_window_tuple_pairs (H k : ℕ) (x : Fin k → Fin H) (hx : Function.Injective x)
    (F : ℕ → ℝ) :
    (∑ a ∈ (tupleSet x).map (windowEmbedding H),
      ∑ b ∈ (tupleSet x).map (windowEmbedding H), F (Nat.dist a b)) =
      ∑ i : Fin k, ∑ j : Fin k, F (Nat.dist (x i).val (x j).val) := by
  classical
  unfold tupleSet
  rw [Finset.sum_map, Finset.sum_image hx.injOn]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_map, Finset.sum_image hx.injOn]
  apply Finset.sum_congr rfl
  intro j hj
  change F (Nat.dist ((x i).val + 1) ((x j).val + 1)) = _
  rw [Nat.dist_add_add_right]

/-- The squared collision-majorant excess over the GPY subset window. -/
noncomputable def collisionSquareSubsetMean (H k Y : ℕ) : ℝ :=
  (∑ S ∈ (Finset.Icc 1 H).powersetCard k, (collisionMajorant S Y - 1) ^ 2) /
    (H : ℝ) ^ k

theorem collisionSquareSubsetMean_nonneg (H k Y : ℕ) :
    0 ≤ collisionSquareSubsetMean H k Y := by
  unfold collisionSquareSubsetMean
  exact div_nonneg (Finset.sum_nonneg (fun S hS => sq_nonneg _))
    (pow_nonneg (Nat.cast_nonneg H) k)

/-- Pointwise reduction of a subset's collision excess to the coordinate-pair
excesses of any injective enumeration. -/
theorem collision_square_le_tuple_pair_sum (H k Y : ℕ) (x : Fin k → Fin H)
    (hx : Function.Injective x) :
    (collisionMajorant ((tupleSet x).map (windowEmbedding H)) Y - 1) ^ 2 ≤
      ∑ i : Fin k, ∑ j : Fin k,
        distanceExcess k Y (Nat.dist (x i).val (x j).val) := by
  let S := (tupleSet x).map (windowEmbedding H)
  have hcard : S.card = k := by
    simp [S, tupleSet, Finset.card_image_of_injective _ hx]
  have h := collisionMajorant_sub_one_sq_le S Y
  rw [hcard] at h
  have heq : (∑ a ∈ S, ∑ b ∈ S, distanceExcess k Y (Nat.dist a b)) =
      ∑ i : Fin k, ∑ j : Fin k,
        distanceExcess k Y (Nat.dist (x i).val (x j).val) :=
    sum_window_tuple_pairs H k x hx (distanceExcess k Y)
  change (collisionMajorant S Y - 1) ^ 2 ≤
    ∑ i : Fin k, ∑ j : Fin k,
      distanceExcess k Y (Nat.dist (x i).val (x j).val)
  rw [← heq]
  exact h

/-- For fixed `k`, the full average of the squared excess is bounded by
`k²` times the squarefree tail and the finite-box boundary term. -/
theorem collisionSquareSubsetMean_le (H k Y : ℕ) (hH : 0 < H) (hY : 2 ≤ Y) :
    collisionSquareSubsetMean H k Y ≤
      (k : ℝ) ^ 2 * finiteTailBound (collisionConstant k) Y H := by
  classical
  let P := (Finset.Icc 1 H).powersetCard k
  let D := distinctTuples H k
  let G : Finset ℕ → ℝ := fun S => (collisionMajorant S Y - 1) ^ 2
  let W : (Fin k → Fin H) → ℝ := fun x => ∑ i : Fin k, ∑ j : Fin k,
    distanceExcess k Y (Nat.dist (x i).val (x j).val)
  let B := finiteTailBound (collisionConstant k) Y H
  have hB : 0 ≤ B := finiteTailBound_nonneg _ _ _
  have hG0 : 0 ≤ ∑ S ∈ P, G S := Finset.sum_nonneg (fun S hS => sq_nonneg _)
  have hfact : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hordered := sum_distinct_eq_factorial_sum_window H k G
  have hcompare : (∑ S ∈ P, G S) ≤
      ∑ x ∈ D, G ((tupleSet x).map (windowEmbedding H)) := by
    rw [hordered]
    nlinarith
  have hpoint : (∑ x ∈ D, G ((tupleSet x).map (windowEmbedding H))) ≤
      ∑ x ∈ D, W x := by
    apply Finset.sum_le_sum
    intro x hx
    exact collision_square_le_tuple_pair_sum H k Y x (Finset.mem_filter.mp hx).2
  have hW0 (x : Fin k → Fin H) : 0 ≤ W x := by
    apply Finset.sum_nonneg
    intro i hi
    exact Finset.sum_nonneg (fun j hj => distanceExcess_nonneg _ _ _)
  have hextend : (∑ x ∈ D, W x) ≤ ∑ x : Fin k → Fin H, W x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x hx hnot => hW0 x)
  have hswap : (∑ x : Fin k → Fin H, W x) =
      ∑ i : Fin k, ∑ j : Fin k, ∑ x : Fin k → Fin H,
        distanceExcess k Y (Nat.dist (x i).val (x j).val) := by
    dsimp [W]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
  have hpair (i j : Fin k) :
      (∑ x : Fin k → Fin H,
        distanceExcess k Y (Nat.dist (x i).val (x j).val)) ≤ (H : ℝ) ^ k * B := by
    by_cases hij : i = j
    · subst j
      simp only [Nat.dist_self, distanceExcess_zero, Finset.sum_const_zero]
      exact mul_nonneg (pow_nonneg (Nat.cast_nonneg H) k) hB
    · exact distanceExcess_sum_le H k Y hY i j hij
  have htotal : (∑ x : Fin k → Fin H, W x) ≤ (k : ℝ) ^ 2 * (H : ℝ) ^ k * B := by
    rw [hswap]
    calc
      _ ≤ ∑ _i : Fin k, ∑ _j : Fin k, (H : ℝ) ^ k * B := by
        exact Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => hpair i j))
      _ = _ := by simp; ring
  have hsum := ((hcompare.trans hpoint).trans hextend).trans htotal
  have hHp : (0 : ℝ) < (H : ℝ) ^ k := pow_pos (by exact_mod_cast hH) _
  change (∑ S ∈ P, G S) / (H : ℝ) ^ k ≤ (k : ℝ) ^ 2 * B
  apply (div_le_iff₀ hHp).2
  nlinarith

/-- Every fixed power of the logarithm is negligible compared with `H`. -/
theorem tendsto_log_pow_div (A : ℕ) :
    Tendsto (fun H : ℕ => (1 + Real.log (H : ℝ)) ^ A / (H : ℝ)) atTop (𝓝 0) := by
  have hmajor := tendsto_logScale_pow_div_sqrt A
  apply squeeze_zero' ?_ ?_ hmajor
  · filter_upwards [] with H
    exact div_nonneg (pow_nonneg (by have := logScale_ge_one H; dsimp [logScale] at *; linarith) A)
      (Nat.cast_nonneg H)
  · filter_upwards [eventually_ge_atTop 1] with H hH
    have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
    have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
    have hsqrt : Real.sqrt (H : ℝ) ≤ (H : ℝ) := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · exact hH0
      · nlinarith
    have hsqrtpos : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hnum : 0 ≤ (1 + Real.log (H : ℝ)) ^ A := by
      apply pow_nonneg
      have := logScale_ge_one H
      dsimp [logScale] at *
      linarith
    exact div_le_div_of_nonneg_left hnum hsqrtpos hsqrt

/-- For each fixed cutoff, the explicit collision bound tends to the
squarefree tail as the box grows. -/
theorem tendsto_finiteTailBound (A Y : ℕ) :
    Tendsto (fun H : ℕ => finiteTailBound A Y H) atTop (𝓝 (squareTail A (Y - 1))) := by
  have hconst : Tendsto (fun _ : ℕ => squareTail A (Y - 1)) atTop (𝓝 (squareTail A (Y - 1))) :=
    tendsto_const_nhds
  have h := hconst.add (tendsto_log_pow_div A)
  simpa [finiteTailBound] using h

/-- The squarefree tail tends to zero as the cutoff tends to infinity. -/
theorem tendsto_squareTail_pred_zero (A : ℕ) :
    Tendsto (fun Y : ℕ => squareTail A (Y - 1)) atTop (𝓝 0) := by
  have hsub : Tendsto (fun Y : ℕ => Y - 1) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (n + 1)] with Y hY
    omega
  exact (tendsto_squareTail_zero A).comp hsub

#print axioms sum_window_tuple_pairs
#print axioms collision_square_le_tuple_pair_sum
#print axioms collisionSquareSubsetMean_le
#print axioms tendsto_log_pow_div
#print axioms tendsto_finiteTailBound
#print axioms tendsto_squareTail_pred_zero

end GPY.CollisionSubsetAverage
