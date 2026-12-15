import Submission.GPY.LocalReduction
import Submission.GPY.TupleShiftSets

/-!
# Pointwise normalization of the GPY local divisor sums

The exact finite local main terms are linear in the interval length `X`.
After dividing by the appropriate power of `log R`, their aggregate
normalizations are just finite pointwise means divided by the fixed positive
GPY constant.  This is purely algebraic and does not assert the asymptotic
values of those pointwise sums.
-/

open Filter Real Finset
open scoped Topology BigOperators

namespace GPY.LocalScaling

open GPY.Detector GPY.DivisorExpansion GPY.Unweighted GPY.MomentComponents
open GPY.MassRemainder GPY.BVQuantitative GPY.PrimeAggregation GPY.Progressions
open GPY.ScaleBounds GPY.Parameters GPY.TupleShiftSets

/-- The GPY point-mass constant before subset averaging. -/
noncomputable def pointMassConstant (k ell : ℕ) : ℝ :=
  (Nat.choose (2 * ell) ell : ℝ) / ((k + 2 * ell).factorial : ℝ)

/-- The GPY constant for one prime shift inside the tuple. -/
noncomputable def pointInsideConstant (k ell : ℕ) : ℝ :=
  pointMassConstant k ell * (2 / ((k : ℝ) + 2 * (ell : ℝ) + 1)) *
    ((2 * (ell : ℝ) + 1) / ((ell : ℝ) + 1))

theorem pointMassConstant_pos (k ell : ℕ) : 0 < pointMassConstant k ell := by
  have hc : 0 < (Nat.choose (2 * ell) ell : ℝ) := by
    exact_mod_cast (Nat.choose_pos (n := 2 * ell) (k := ell) (by omega))
  have hf : 0 < ((k + 2 * ell).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  unfold pointMassConstant
  positivity

theorem massConstant_eq_pointMassConstant (k ell : ℕ) :
    massConstant k ell = pointMassConstant k ell / (k.factorial : ℝ) := by
  rfl

/-- Summing the `k` inside shifts produces exactly the GPY coefficient. -/
theorem mul_pointInsideConstant (k ell : ℕ) :
    (k : ℝ) * pointInsideConstant k ell =
      pointMassConstant k ell * coefficient k ell := by
  unfold pointInsideConstant coefficient
  ring

/-- Local unweighted main term normalized at interval length one. -/
noncomputable def pointMass (R k ell : ℕ) (S : Finset ℕ) : ℝ :=
  unweightedMain 1 R S (gpyCoefficient R ell S) / Real.log (R : ℝ) ^ (k + 2 * ell)

/-- Local prime main term for one inside shift, normalized by the additional
power of `log R`. -/
noncomputable def pointInside (R k ell h : ℕ) (S : Finset ℕ) : ℝ :=
  primeLocalMain 1 R ell h S / Real.log (R : ℝ) ^ (k + 2 * ell + 1)

/-- Local prime main term for one outside shift. -/
noncomputable def pointOutside (R k ell h : ℕ) (S : Finset ℕ) : ℝ :=
  primeLocalMain 1 R ell h S / Real.log (R : ℝ) ^ (k + 2 * ell)

/-- The unweighted local lcm sum is linear in the interval length. -/
theorem unweightedMain_linear (X R : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) :
    unweightedMain X R S w = (X : ℝ) * unweightedMain 1 R S w := by
  classical
  unfold unweightedMain
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  push_cast
  ring

/-- The prime-weighted local lcm sum is also linear in the interval length. -/
theorem primeLocalMain_linear (X R ell h : ℕ) (S : Finset ℕ) :
    primeLocalMain X R ell h S = (X : ℝ) * primeLocalMain 1 R ell h S := by
  classical
  unfold primeLocalMain rootMain
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  push_cast
  ring

/-- The aggregate mass is exactly a scaled normalized point-mass sum. -/
theorem localMass_div_baseScale_eq (X H R k ell : ℕ)
    (hX : 0 < X) (hH : 0 < H) (hR : 2 ≤ R) :
    localMass X H R k ell / baseScale X H R k ell =
      ((∑ S ∈ tupleWindow H k, pointMass R k ell S) / (H : ℝ) ^ k) /
        massConstant k ell := by
  classical
  have hX0 : (X : ℝ) ≠ 0 := by exact_mod_cast hX.ne'
  have hH0 : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  have hL0 : Real.log (R : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < R by omega)))
  have hC0 : massConstant k ell ≠ 0 := ne_of_gt (massConstant_pos k ell)
  have hmass : localMass X H R k ell = (X : ℝ) *
      ∑ S ∈ tupleWindow H k, unweightedMain 1 R S (gpyCoefficient R ell S) := by
    unfold localMass tupleWindow
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun S hS => unweightedMain_linear X R S _)
  have hpoint : (∑ S ∈ tupleWindow H k, pointMass R k ell S) =
      (∑ S ∈ tupleWindow H k, unweightedMain 1 R S (gpyCoefficient R ell S)) /
        Real.log (R : ℝ) ^ (k + 2 * ell) := by
    rw [Finset.sum_div]
    rfl
  rw [hmass, hpoint, baseScale_eq]
  field_simp

/-- The inside local moment is the normalized inside-pair point sum divided
by the fixed GPY mass constant. -/
theorem localInside_div_baseScale_eq (X H R k ell : ℕ)
    (hX : 0 < X) (hH : 0 < H) (hR : 2 ≤ R) :
    localInside X H R k ell / (baseScale X H R k ell * Real.log (R : ℝ)) =
      ((∑ sh ∈ insidePairs H k, pointInside R k ell sh.2 sh.1) / (H : ℝ) ^ k) /
        massConstant k ell := by
  classical
  have hX0 : (X : ℝ) ≠ 0 := by exact_mod_cast hX.ne'
  have hH0 : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  have hL0 : Real.log (R : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < R by omega)))
  have hC0 : massConstant k ell ≠ 0 := ne_of_gt (massConstant_pos k ell)
  have hmain : localInside X H R k ell = (X : ℝ) *
      ∑ sh ∈ insidePairs H k, primeLocalMain 1 R ell sh.2 sh.1 := by
    rw [sum_insidePairs_eq, Finset.mul_sum]
    unfold localInside tupleWindow
    apply Finset.sum_congr rfl
    intro S hS
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun h hh => primeLocalMain_linear X R ell h S)
  have hpoint : (∑ sh ∈ insidePairs H k, pointInside R k ell sh.2 sh.1) =
      (∑ sh ∈ insidePairs H k, primeLocalMain 1 R ell sh.2 sh.1) /
        Real.log (R : ℝ) ^ (k + 2 * ell + 1) := by
    rw [Finset.sum_div]
    rfl
  rw [hmain, hpoint, baseScale_eq, pow_succ]
  field_simp

/-- The outside local moment is the normalized outside-pair point sum
with denominator `H^(k+1)`, divided by the GPY mass constant. -/
theorem localOutside_div_baseScale_eq (X H R k ell : ℕ)
    (hX : 0 < X) (hH : 0 < H) (hR : 2 ≤ R) :
    localOutside X H R k ell / (baseScale X H R k ell * (H : ℝ)) =
      ((∑ sh ∈ outsidePairs H k, pointOutside R k ell sh.2 sh.1) /
        (H : ℝ) ^ (k + 1)) / massConstant k ell := by
  classical
  have hX0 : (X : ℝ) ≠ 0 := by exact_mod_cast hX.ne'
  have hH0 : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  have hL0 : Real.log (R : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < R by omega)))
  have hC0 : massConstant k ell ≠ 0 := ne_of_gt (massConstant_pos k ell)
  have hmain : localOutside X H R k ell = (X : ℝ) *
      ∑ sh ∈ outsidePairs H k, primeLocalMain 1 R ell sh.2 sh.1 := by
    rw [sum_outsidePairs_eq, Finset.mul_sum]
    unfold localOutside tupleWindow
    apply Finset.sum_congr rfl
    intro S hS
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun h hh => primeLocalMain_linear X R ell h S)
  have hpoint : (∑ sh ∈ outsidePairs H k, pointOutside R k ell sh.2 sh.1) =
      (∑ sh ∈ outsidePairs H k, primeLocalMain 1 R ell sh.2 sh.1) /
        Real.log (R : ℝ) ^ (k + 2 * ell) := by
    rw [Finset.sum_div]
    rfl
  rw [hmain, hpoint, baseScale_eq, pow_succ]
  field_simp

#print axioms mul_pointInsideConstant
#print axioms unweightedMain_linear
#print axioms primeLocalMain_linear
#print axioms localMass_div_baseScale_eq
#print axioms localInside_div_baseScale_eq
#print axioms localOutside_div_baseScale_eq

end GPY.LocalScaling
