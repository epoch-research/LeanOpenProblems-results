import Submission.GPY.CollisionCounting

/-!
# Averaging the large-prime collision majorant

This file combines the squarefree-divisor expansion with the elementary
pair-congruence count.  For fixed tuple size, the mean square of the excess
of the collision majorant is bounded by a vanishing squarefree tail plus a
finite-box logarithmic error.
-/

open Filter Real Finset
open scoped Topology BigOperators ArithmeticFunction.omega

namespace GPY.CollisionAverage

open GPY.SingularBoxes GPY.SingularDistinct GPY.SubsetCounting GPY.SingularSubsets
open GPY.SingularCollision GPY.CollisionProduct GPY.CollisionPowers GPY.CollisionDivisors
open GPY.CollisionCounting GPY.DivisorHarmonic GPY.DivisorSquareTail

/-- The natural coefficient for the squared collision-majorant estimate. -/
def collisionConstant (k : ℕ) : ℕ := powerConstant k (2 * k ^ 2)

/-- Excess arising from one pair of coordinates. -/
noncomputable def distanceExcess (k Y d : ℕ) : ℝ :=
  gapWeight k Y d ^ (2 * k ^ 2) - 1

theorem distanceExcess_nonneg (k Y d : ℕ) : 0 ≤ distanceExcess k Y d := by
  unfold distanceExcess
  exact sub_nonneg.mpr (one_le_pow₀ (gapWeight_ge_one k Y d))

theorem distanceExcess_zero (k Y : ℕ) : distanceExcess k Y 0 = 0 := by
  simp [distanceExcess, gapWeight_zero]

/-- The elementary squarefree-divisor tail used in the collision average. -/
noncomputable def finiteTailBound (A Y H : ℕ) : ℝ :=
  squareTail A (Y - 1) + (1 + Real.log (H : ℝ)) ^ A / (H : ℝ)

theorem finiteTailBound_nonneg (A Y H : ℕ) : 0 ≤ finiteTailBound A Y H := by
  unfold finiteTailBound
  have hl : 0 ≤ 1 + Real.log (H : ℝ) := by
    have := Real.log_natCast_nonneg H
    linarith
  exact add_nonneg (squareTail_nonneg A (Y - 1))
    (div_nonneg (pow_nonneg hl A) (Nat.cast_nonneg H))

/-- Any two elements of `[0,H)` have distance less than `H`. -/
theorem fin_distance_lt (H : ℕ) (a b : Fin H) : Nat.dist a.val b.val < H := by
  by_cases hab : a.val ≤ b.val
  · rw [Nat.dist_eq_sub_of_le hab]
    have := b.isLt
    omega
  · have hba : b.val ≤ a.val := by omega
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hba]
    have := a.isLt
    omega

/-- A one-distance excess is bounded by divisibility indicators for
squarefree moduli in `[Y,H]`. -/
theorem distanceExcess_le_indicators (H k Y : ℕ) (hY : 2 ≤ Y) (a b : Fin H) :
    distanceExcess k Y (Nat.dist a.val b.val) ≤
      ∑ m ∈ (Finset.Icc Y H).filter Squarefree,
        if m ∣ Nat.dist a.val b.val then divisorWeight (collisionConstant k) m else 0 := by
  classical
  let d := Nat.dist a.val b.val
  let A := collisionConstant k
  let T := (Finset.Icc Y H).filter Squarefree
  let U := largeSquarefreeDivisors Y d
  have hbase : distanceExcess k Y d ≤ ∑ m ∈ U, divisorWeight A m := by
    exact gapWeight_pow_sub_one_le_divisors k (2 * k ^ 2) Y d hY
  have hsub : U ⊆ T := by
    intro m hm
    have hm' := Finset.mem_filter.mp hm
    have hmi := Finset.mem_Icc.mp hm'.1
    have hdH : d ≤ H := (fin_distance_lt H a b).le
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmi.1, hmi.2.trans hdH⟩, hm'.2.1⟩
  let f : ℕ → ℝ := fun m => if m ∣ d then divisorWeight A m else 0
  have heq : (∑ m ∈ U, divisorWeight A m) = ∑ m ∈ U, f m := by
    apply Finset.sum_congr rfl
    intro m hm
    have hdvd : m ∣ d := (Finset.mem_filter.mp hm).2.2
    simp [f, hdvd]
  have hmaj : (∑ m ∈ U, f m) ≤ ∑ m ∈ T, f m := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro m hm hnot
    dsimp [f]
    split_ifs <;> simp [divisorWeight_nonneg]
  exact hbase.trans (heq.le.trans hmaj)

/-- The finite weighted pair-collision sum is bounded by an infinite
squarefree tail plus a harmonic boundary error. -/
theorem weighted_pair_moduli_le (A Y H : ℕ) (hY : 2 ≤ Y) :
    (∑ m ∈ (Finset.Icc Y H).filter Squarefree,
      divisorWeight A m * (1 / (m : ℝ) + 1 / (H : ℝ))) ≤ finiteTailBound A Y H := by
  classical
  let T := (Finset.Icc Y H).filter Squarefree
  let U := (Finset.Ioc (Y - 1) H).filter Squarefree
  let V := (Finset.Icc 1 H).filter Squarefree
  have hTU : T ⊆ U := by
    intro m hm
    have hm' := Finset.mem_filter.mp hm
    have hmi := Finset.mem_Icc.mp hm'.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hmi.2⟩, hm'.2⟩
  have hTV : T ⊆ V := by
    intro m hm
    have hm' := Finset.mem_filter.mp hm
    have hmi := Finset.mem_Icc.mp hm'.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hmi.2⟩, hm'.2⟩
  have hsq : (∑ m ∈ T, ((A ^ ω m : ℕ) : ℝ) / (m : ℝ) ^ 2) ≤ squareTail A (Y - 1) := by
    calc
      _ ≤ ∑ m ∈ U, ((A ^ ω m : ℕ) : ℝ) / (m : ℝ) ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hTU
        intro m hm hnot
        positivity
      _ ≤ _ := finite_square_tail_le A (Y - 1) H
  have hharm : (∑ m ∈ T, divisorWeight A m) ≤ (1 + Real.log (H : ℝ)) ^ A := by
    calc
      _ ≤ ∑ m ∈ V, divisorWeight A m :=
        Finset.sum_le_sum_of_subset_of_nonneg hTV (fun m hm hnot => divisorWeight_nonneg A m)
      _ ≤ _ := sum_squarefree_factorWeight_le_log A H
  have hdecomp : (∑ m ∈ T, divisorWeight A m * (1 / (m : ℝ) + 1 / (H : ℝ))) =
      (∑ m ∈ T, ((A ^ ω m : ℕ) : ℝ) / (m : ℝ) ^ 2) +
        (∑ m ∈ T, divisorWeight A m) / (H : ℝ) := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    unfold divisorWeight
    ring
  rw [hdecomp]
  exact add_le_add hsq (div_le_div_of_nonneg_right hharm (Nat.cast_nonneg H))

/-- A fixed pair of distinct tuple coordinates has a controlled mean excess. -/
theorem distanceExcess_sum_le (H k Y : ℕ) (hY : 2 ≤ Y)
    (i j : Fin k) (hij : i ≠ j) :
    (∑ x : Fin k → Fin H, distanceExcess k Y (Nat.dist (x i).val (x j).val)) ≤
      (H : ℝ) ^ k * finiteTailBound (collisionConstant k) Y H := by
  classical
  let T := (Finset.Icc Y H).filter Squarefree
  let A := collisionConstant k
  let indicator (m : ℕ) (x : Fin k → Fin H) : ℝ :=
    if m ∣ Nat.dist (x i).val (x j).val then 1 else 0
  have hpoint (x : Fin k → Fin H) :
      distanceExcess k Y (Nat.dist (x i).val (x j).val) ≤
        ∑ m ∈ T, divisorWeight A m * indicator m x := by
    have h := distanceExcess_le_indicators H k Y hY (x i) (x j)
    apply h.trans_eq
    apply Finset.sum_congr rfl
    intro m hm
    dsimp [indicator]
    split_ifs <;> simp [A]
  have hswap : (∑ x : Fin k → Fin H, ∑ m ∈ T, divisorWeight A m * indicator m x) =
      ∑ m ∈ T, divisorWeight A m * ∑ x : Fin k → Fin H, indicator m x := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mul_sum]
  have hterm (m : ℕ) (hm : m ∈ T) :
      divisorWeight A m * (∑ x : Fin k → Fin H, indicator m x) ≤
        divisorWeight A m * ((H : ℝ) ^ k * (1 / (m : ℝ) + 1 / (H : ℝ))) := by
    have hm' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hmp : 0 < m := by omega
    exact mul_le_mul_of_nonneg_left (tuple_pair_sum_le H k m i j hij hmp)
      (divisorWeight_nonneg A m)
  calc
    _ ≤ ∑ x : Fin k → Fin H, ∑ m ∈ T, divisorWeight A m * indicator m x :=
      Finset.sum_le_sum (fun x hx => hpoint x)
    _ = ∑ m ∈ T, divisorWeight A m * ∑ x : Fin k → Fin H, indicator m x := hswap
    _ ≤ ∑ m ∈ T, divisorWeight A m *
        ((H : ℝ) ^ k * (1 / (m : ℝ) + 1 / (H : ℝ))) := Finset.sum_le_sum hterm
    _ = (H : ℝ) ^ k * ∑ m ∈ T,
        divisorWeight A m * (1 / (m : ℝ) + 1 / (H : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (weighted_pair_moduli_le A Y H hY)
      (pow_nonneg (Nat.cast_nonneg H) k)

#print axioms fin_distance_lt
#print axioms distanceExcess_le_indicators
#print axioms weighted_pair_moduli_le
#print axioms distanceExcess_sum_le

end GPY.CollisionAverage
