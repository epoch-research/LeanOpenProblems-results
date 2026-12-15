import Submission.GPY.SmoothModelConstants

/-!
# Finite combinations of GPY divisor coefficients

This file supplies the exact algebra needed to pass from mixed local forms
to the square of any fixed finite linear combination of truncated GPY
weights.  No prime-distribution hypothesis is used.
-/

open Complex Real Finset Filter Set MeasureTheory
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 6000000
namespace GPY.MixedCombination
open GPY.MixedFiniteIntegral GPY.MixedHighSmoothLocal GPY.GenericDiagonal GPY.SelbergBridge
open GPY.DivisorExpansion GPY.Detector GPY.ErrorMultiplicity

/-- A finite combination of the original GPY coefficients, normalized so
that each monomial has the common overall scale `(log R)^k`. -/
noncomputable def combinedCoefficient (R : ℕ) (S : Finset ℕ) (I : Finset ℕ)
    (degree : ℕ → ℕ) (c : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ i ∈ I, (c i / Real.log (R : ℝ) ^ degree i) * gpyCoefficient R (degree i) S d

/-- The actual truncated divisor weight associated to the combination. -/
noncomputable def combinedTruncated (R : ℕ) (S : Finset ℕ) (I : Finset ℕ)
    (degree : ℕ → ℕ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  divisorWeight (Finset.Icc 1 R) (combinedCoefficient R S I degree c) S n

/-- Sum of squares over the selected tuples remains nonnegative, even if
some coefficients in the finite linear combination are negative. -/
noncomputable def combinedAggregateWeight (R H k : ℕ) (I : Finset ℕ)
    (degree : ℕ → ℕ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ S ∈ (Finset.Icc 1 H).powersetCard k, (combinedTruncated R S I degree c n) ^ 2

theorem combinedAggregateWeight_nonneg (R H k : ℕ) (I : Finset ℕ)
    (degree : ℕ → ℕ) (c : ℕ → ℝ) (n : ℕ) :
    0 ≤ combinedAggregateWeight R H k I degree c n := by
  classical
  unfold combinedAggregateWeight
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- All combined coefficients still vanish off the squarefree integers. -/
theorem combinedCoefficient_squarefree_support (R : ℕ) (S : Finset ℕ) (I : Finset ℕ)
    (degree : ℕ → ℕ) (c : ℕ → ℝ) (d : ℕ) (hd : ¬ Squarefree d) :
    combinedCoefficient R S I degree c d = 0 := by
  unfold combinedCoefficient
  apply Finset.sum_eq_zero
  intro i hi
  rw [gpyCoefficient_squarefree_support R (degree i) S d hd, mul_zero]

/-- Padding distributes through a finite linear combination. -/
theorem padded_combinedCoefficient (R : ℕ) (S : Finset ℕ) (I : Finset ℕ)
    (degree : ℕ → ℕ) (c : ℕ → ℝ) (d : ℕ) :
    paddedWeight R (combinedCoefficient R S I degree c) d =
      ∑ i ∈ I, (c i / Real.log (R : ℝ) ^ degree i) *
        paddedWeight R (gpyCoefficient R (degree i) S) d := by
  classical
  by_cases hd : d ∈ Finset.Icc 1 R
  · simp [paddedWeight, combinedCoefficient, hd]
  · simp [paddedWeight, hd]

/-- The local bilinear form is linear in its first argument. -/
theorem localBilinear_sum_left (W : ℕ) (ν : ArithmeticFunction ℝ) (I : Finset ℕ)
    (f : ℕ → ℕ → ℝ) (w : ℕ → ℝ) :
    localBilinear W ν (fun d => ∑ i ∈ I, f i d) w =
      ∑ i ∈ I, localBilinear W ν (f i) w := by
  classical
  unfold localBilinear
  simp_rw [Finset.sum_mul]
  calc
    _ = ∑ d ∈ W.divisors, ∑ i ∈ I, ∑ e ∈ W.divisors, f i d * w e * ν (Nat.lcm d e) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_comm]
    _ = _ := by rw [Finset.sum_comm]

/-- The local bilinear form is linear in its second argument. -/
theorem localBilinear_sum_right (W : ℕ) (ν : ArithmeticFunction ℝ) (I : Finset ℕ)
    (w : ℕ → ℝ) (f : ℕ → ℕ → ℝ) :
    localBilinear W ν w (fun d => ∑ i ∈ I, f i d) =
      ∑ i ∈ I, localBilinear W ν w (f i) := by
  classical
  unfold localBilinear
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ d ∈ W.divisors, ∑ i ∈ I, ∑ e ∈ W.divisors, w d * f i e * ν (Nat.lcm d e) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_comm]
    _ = _ := by rw [Finset.sum_comm]

/-- Scaling the two arguments scales the mixed form bilinearly. -/
theorem localBilinear_scale (W : ℕ) (ν : ArithmeticFunction ℝ)
    (a b : ℝ) (v w : ℕ → ℝ) :
    localBilinear W ν (fun d => a * v d) (fun d => b * w d) =
      (a * b) * localBilinear W ν v w := by
  unfold localBilinear
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  ring

/-- A quadratic form of a finite combination expands into the sum of its
mixed local forms. -/
theorem localQuadratic_combination (W : ℕ) (ν : ArithmeticFunction ℝ) (I : Finset ℕ)
    (a : ℕ → ℝ) (f : ℕ → ℕ → ℝ) :
    localQuadratic W ν (fun d => ∑ i ∈ I, a i * f i d) =
      ∑ i ∈ I, ∑ j ∈ I, (a i * a j) * localBilinear W ν (f i) (f j) := by
  rw [← localBilinear_self]
  rw [localBilinear_sum_left]
  apply Finset.sum_congr rfl
  intro i hi
  rw [localBilinear_sum_right]
  apply Finset.sum_congr rfl
  intro j hj
  exact localBilinear_scale W ν (a i) (a j) (f i) (f j)

/-- Exact finite mixed expansion for the combined GPY local quadratic form. -/
theorem combined_localQuadratic_expansion (R : ℕ) (S : Finset ℕ)
    (ν : ArithmeticFunction ℝ) (I : Finset ℕ) (degree : ℕ → ℕ) (c : ℕ → ℝ) :
    localQuadratic (primorial R) ν (paddedWeight R (combinedCoefficient R S I degree c)) =
      ∑ i ∈ I, ∑ j ∈ I,
        ((c i / Real.log (R : ℝ) ^ degree i) * (c j / Real.log (R : ℝ) ^ degree j)) *
          localBilinear (primorial R) ν (paddedWeight R (gpyCoefficient R (degree i) S))
            (paddedWeight R (gpyCoefficient R (degree j) S)) := by
  have hpad : paddedWeight R (combinedCoefficient R S I degree c) =
      fun d => ∑ i ∈ I, (c i / Real.log (R : ℝ) ^ degree i) *
        paddedWeight R (gpyCoefficient R (degree i) S) d := by
    funext d
    exact padded_combinedCoefficient R S I degree c d
  rw [hpad]
  exact localQuadratic_combination (primorial R) ν I
    (fun i => c i / Real.log (R : ℝ) ^ degree i)
    (fun i => paddedWeight R (gpyCoefficient R (degree i) S))

/-- After normalizing by the common power of `log R`, the combined local form
is a finite linear combination of normalized mixed point forms. -/
theorem combined_localQuadratic_normalized (R k d : ℕ) (S : Finset ℕ)
    (hR : 2 ≤ R) (hd : d ≤ k)
    (ν : ArithmeticFunction ℝ) (I : Finset ℕ) (degree : ℕ → ℕ) (c : ℕ → ℝ) :
    localQuadratic (primorial R) ν (paddedWeight R (combinedCoefficient R S I degree c)) /
      Real.log (R : ℝ) ^ (2 * k - d) =
        ∑ i ∈ I, ∑ j ∈ I, c i * c j * mixedPoint R k (degree i) (degree j) d S ν := by
  let L : ℝ := Real.log (R : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hL0 : L ≠ 0 := ne_of_gt hL
  rw [combined_localQuadratic_expansion, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  unfold mixedPoint
  change ((c i / L ^ degree i) * (c j / L ^ degree j) * _) / L ^ (2 * k - d) =
    c i * c j * (_ / L ^ ((k + degree i) + (k + degree j) - d))
  have hexp : (k + degree i) + (k + degree j) - d =
      degree i + degree j + (2 * k - d) := by omega
  rw [hexp, pow_add, pow_add]
  field_simp
  <;> ring

#print axioms combinedAggregateWeight_nonneg
#print axioms combinedCoefficient_squarefree_support
#print axioms padded_combinedCoefficient
#print axioms localBilinear_sum_left
#print axioms localBilinear_sum_right
#print axioms localQuadratic_combination
#print axioms combined_localQuadratic_expansion
#print axioms combined_localQuadratic_normalized
end GPY.MixedCombination
