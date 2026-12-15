import Submission.GPY.CombinedPointMeans

/-!
# Exact scaling of combined local GPY moments

The local mass and prime moments are exactly the point means multiplied by
`X H^k (log R)^k`, with an extra `log R` for inside shifts and an extra `H`
for outside shifts.  These identities are purely algebraic.
-/

open Filter Real Finset
open scoped Topology BigOperators
set_option maxHeartbeats 8000000
namespace GPY.CombinedLocalScaling
open GPY.Bridge GPY.Detector GPY.DivisorExpansion GPY.Unweighted GPY.LocalScaling
open GPY.CombinedMoments GPY.CombinedRemainder GPY.CombinedLocal GPY.CombinedPointMeans
open GPY.MixedCombination GPY.SelbergBridge GPY.GenericDiagonal GPY.RootDensity
open GPY.TupleShiftSets

/-- Common positive scale, without the fixed model constant or final log. -/
noncomputable def combinedBase (X H R k : ℕ) : ℝ :=
  (X : ℝ) * (H : ℝ) ^ k * Real.log (R : ℝ) ^ k

theorem combinedBase_pos {X H R k : ℕ} (hX : 0 < X) (hH : 0 < H) (hR : 2 ≤ R) :
    0 < combinedBase X H R k := by
  have hXp : (0 : ℝ) < X := by exact_mod_cast hX
  have hHp : (0 : ℝ) < H := by exact_mod_cast hH
  have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  unfold combinedBase
  positivity

/-- Exact unweighted local-main-term scaling. -/
theorem combinedLocalMass_div_base (X H R k : ℕ) (I : Finset ℕ)
    (degree : ℕ → ℕ) (c : ℕ → ℝ) (hX : 0 < X) (hH : 0 < H) (hR : 2 ≤ R) :
    combinedLocalMass X H R k I degree c / combinedBase X H R k =
      combinedPointMassMean H R k I degree c := by
  classical
  have hX0 : (X : ℝ) ≠ 0 := by exact_mod_cast hX.ne'
  have hH0 : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  have hL0 : Real.log (R : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < R by omega)))
  let Q : Finset ℕ → ℝ := fun S => localQuadratic (primorial R) (massDensity S)
    (paddedWeight R (combinedCoefficient R S I degree c))
  have hmass : combinedLocalMass X H R k I degree c = (X : ℝ) * ∑ S ∈ tupleWindow H k, Q S := by
    unfold combinedLocalMass tupleWindow
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    rw [unweightedMain_linear, unweightedMain_eq_primorial R S _
      (combinedCoefficient_squarefree_support R S I degree c)]
    rfl
  have hpoint : (∑ S ∈ tupleWindow H k, combinedPoint R k k S (massDensity S) I degree c) =
      (∑ S ∈ tupleWindow H k, Q S) / Real.log (R : ℝ) ^ k := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro S hS
    unfold combinedPoint
    rw [show 2 * k - k = k by omega]
  unfold combinedPointMassMean
  rw [hmass, hpoint]
  unfold combinedBase
  field_simp

/-- Exact local inside-moment scaling. -/
theorem combinedLocalInside_div_base (X H R k : ℕ) (I : Finset ℕ)
    (degree : ℕ → ℕ) (c : ℕ → ℝ) (hX : 0 < X) (hH : 0 < H) (hR : 2 ≤ R) (hk : 0 < k) :
    combinedLocalInside X H R k I degree c / (combinedBase X H R k * Real.log (R : ℝ)) =
      combinedPointInsideMean H R k I degree c := by
  classical
  have hX0 : (X : ℝ) ≠ 0 := by exact_mod_cast hX.ne'
  have hH0 : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  have hL0 : Real.log (R : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < R by omega)))
  let Q : Finset ℕ × ℕ → ℝ := fun sh => localQuadratic (primorial R) (primeDensity sh.1 sh.2)
    (paddedWeight R (combinedCoefficient R sh.1 I degree c))
  have hmain : combinedLocalInside X H R k I degree c = (X : ℝ) * ∑ sh ∈ insidePairs H k, Q sh := by
    rw [sum_insidePairs_eq, Finset.mul_sum]
    unfold combinedLocalInside tupleWindow
    apply Finset.sum_congr rfl
    intro S hS
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    exact generalPrimeLocal_eq_quadratic X R h S _ (combinedCoefficient_squarefree_support R S I degree c)
  have hpoint : (∑ sh ∈ insidePairs H k,
      combinedPoint R k (k - 1) sh.1 (primeDensity sh.1 sh.2) I degree c) =
      (∑ sh ∈ insidePairs H k, Q sh) / Real.log (R : ℝ) ^ (k + 1) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro sh hsh
    unfold combinedPoint
    rw [show 2 * k - (k - 1) = k + 1 by omega]
  unfold combinedPointInsideMean
  rw [hmain, hpoint]
  unfold combinedBase
  rw [pow_succ]
  field_simp

/-- Exact local outside-moment scaling. -/
theorem combinedLocalOutside_div_base (X H R k : ℕ) (I : Finset ℕ)
    (degree : ℕ → ℕ) (c : ℕ → ℝ) (hX : 0 < X) (hH : 0 < H) (hR : 2 ≤ R) :
    combinedLocalOutside X H R k I degree c / (combinedBase X H R k * (H : ℝ)) =
      combinedPointOutsideMean H R k I degree c := by
  classical
  have hX0 : (X : ℝ) ≠ 0 := by exact_mod_cast hX.ne'
  have hH0 : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  have hL0 : Real.log (R : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < R by omega)))
  let Q : Finset ℕ × ℕ → ℝ := fun sh => localQuadratic (primorial R) (primeDensity sh.1 sh.2)
    (paddedWeight R (combinedCoefficient R sh.1 I degree c))
  have hmain : combinedLocalOutside X H R k I degree c = (X : ℝ) * ∑ sh ∈ outsidePairs H k, Q sh := by
    rw [sum_outsidePairs_eq, Finset.mul_sum]
    unfold combinedLocalOutside tupleWindow
    apply Finset.sum_congr rfl
    intro S hS
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    exact generalPrimeLocal_eq_quadratic X R h S _ (combinedCoefficient_squarefree_support R S I degree c)
  have hpoint : (∑ sh ∈ outsidePairs H k,
      combinedPoint R k k sh.1 (primeDensity sh.1 sh.2) I degree c) =
      (∑ sh ∈ outsidePairs H k, Q sh) / Real.log (R : ℝ) ^ k := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro sh hsh
    unfold combinedPoint
    rw [show 2 * k - k = k by omega]
  unfold combinedPointOutsideMean
  rw [hmain, hpoint]
  unfold combinedBase
  rw [pow_succ]
  field_simp

#print axioms combinedBase_pos
#print axioms combinedLocalMass_div_base
#print axioms combinedLocalInside_div_base
#print axioms combinedLocalOutside_div_base
end GPY.CombinedLocalScaling
