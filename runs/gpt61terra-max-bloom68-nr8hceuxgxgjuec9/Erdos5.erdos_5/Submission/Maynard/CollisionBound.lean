import Submission.Maynard.CollisionCoprime

/-!
# Pointwise majorant for a multidimensional collision term

For bounded `y` data, a directed-edge term is bounded by the product of
`1/φ(uᵢ)` over ordinary diagonal coordinates and `1/φ(sₐ)²` over directed
edges.  This uses the product-squarefree support to factor the two required
vector totients; no tail asymptotic is claimed here.
-/

open Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Maynard.CollisionBound

open Maynard.CoefficientSupport Maynard.IdealDiagonal Maynard.DualDiagonal
open Maynard.CollisionKernel Maynard.CollisionCoordinates Maynard.CollisionTail
open Maynard.CollisionCoprime

/-- The absolute value of each real Möbius value is at most one. -/
theorem abs_moebius_real_le_one (n : ℕ) : |((μ n : ℤ) : ℝ)| ≤ 1 := by
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

/-- A product of coordinate Möbius values has absolute value at most one. -/
theorem abs_vectorMu_le_one {k : ℕ} (u : Fin k → ℕ) : |vectorMu u| ≤ 1 := by
  unfold vectorMu
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ _i : Fin k, (1 : ℝ) := by
      apply Finset.prod_le_prod
      · intro i hi
        exact abs_nonneg _
      · intro i hi
        exact abs_moebius_real_le_one _
    _ = 1 := by simp

/-- The same uniform bound for the product over collision edges. -/
theorem abs_edgeMu_le_one {k : ℕ} (s : Edge k → ℕ) : |edgeMu s| ≤ 1 := by
  unfold edgeMu
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ _a : Edge k, (1 : ℝ) := by
      apply Finset.prod_le_prod
      · intro a ha
        exact abs_nonneg _
      · intro a ha
        exact abs_moebius_real_le_one _
    _ = 1 := by simp

/-- Every diagonal divisor of a valid required vector is itself valid. -/
theorem diagonal_valid_of_required {k R W : ℕ} {u : Fin k → ℕ} {s : Edge k → ℕ}
    (hv : ValidRequired (R := R) (W := W) u s) : u ∈ validVectors k R W :=
  valid_of_vectorDvd hv.1 (required_components_divide u s).1

/-- A valid required pair has positive diagonal and edge totient products. -/
theorem required_totients_pos {k R W : ℕ} {u : Fin k → ℕ} {s : Edge k → ℕ}
    (hv : ValidRequired (R := R) (W := W) u s) :
    0 < vectorPhi u ∧ 0 < edgePhi s := by
  have hu := mem_validVectors_iff.mp (diagonal_valid_of_required hv)
  constructor
  · unfold vectorPhi
    apply Finset.prod_pos
    intro i hi
    exact_mod_cast Nat.totient_pos.mpr (hu.1 i)
  · unfold edgePhi
    apply Finset.prod_pos
    intro a ha
    have hedges := (required_components_divide u s).2.2
    have hL := mem_validVectors_iff.mp hv.1
    have hspos : 0 < s a := Nat.pos_of_dvd_of_pos (hedges a).1 (hL.1 a.val.1)
    exact_mod_cast Nat.totient_pos.mpr hspos

/-- A pointwise collision majorant, uniform in the support and all finite
scales.  The product on the right includes all directed edge variables. -/
theorem abs_yEdgeTerm_le {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hy : ∀ r ∈ Y, |y r| ≤ 1)
    (u : Fin k → ℕ) (s : Edge k → ℕ) :
    |yEdgeTerm Y y u s| ≤
      (1 / vectorPhi u) * ∏ a : Edge k, 1 / (((s a).totient : ℝ) ^ 2) := by
  classical
  by_cases hn : yEdgeTerm Y y u s = 0
  · rw [hn, abs_zero]
    apply mul_nonneg
    · exact div_nonneg (by norm_num) (Finset.prod_nonneg (fun i hi => Nat.cast_nonneg _))
    · exact Finset.prod_nonneg (fun a ha => div_nonneg (by norm_num) (sq_nonneg _))
  · have hsupport := yEdgeTerm_support Y y u s hn
    have hv : ValidRequired (R := R) (W := W) u s := ⟨hY hsupport.1, hY hsupport.2⟩
    have hphi := required_vectorPhi_factor hv
    have hpos := required_totients_pos hv
    let V := vectorPhi u
    let E := edgePhi s
    have hV : 0 < V := hpos.1
    have hE : 0 < E := hpos.2
    have hVE : 0 < V * E := mul_pos hV hE
    have hyL : |extendedY Y y (leftRequired u s)| ≤ 1 := by
      simpa [extendedY, hsupport.1] using hy _ hsupport.1
    have hyR : |extendedY Y y (rightRequired u s)| ≤ 1 := by
      simpa [extendedY, hsupport.2] using hy _ hsupport.2
    have hL : |vectorMu (leftRequired u s) / vectorPhi (leftRequired u s) *
        extendedY Y y (leftRequired u s)| ≤ 1 / (V * E) := by
      rw [abs_mul, abs_div, hphi.1, abs_of_pos hVE]
      have hm : |vectorMu (leftRequired u s)| * |extendedY Y y (leftRequired u s)| ≤ 1 :=
        mul_le_one₀ (abs_vectorMu_le_one _) (abs_nonneg _) hyL
      calc
        _ = (|vectorMu (leftRequired u s)| * |extendedY Y y (leftRequired u s)|) /
            (V * E) := by ring
        _ ≤ 1 / (V * E) := div_le_div_of_nonneg_right hm hVE.le
    have hR : |vectorMu (rightRequired u s) / vectorPhi (rightRequired u s) *
        extendedY Y y (rightRequired u s)| ≤ 1 / (V * E) := by
      rw [abs_mul, abs_div, hphi.2, abs_of_pos hVE]
      have hm : |vectorMu (rightRequired u s)| * |extendedY Y y (rightRequired u s)| ≤ 1 :=
        mul_le_one₀ (abs_vectorMu_le_one _) (abs_nonneg _) hyR
      calc
        _ = (|vectorMu (rightRequired u s)| * |extendedY Y y (rightRequired u s)|) /
            (V * E) := by ring
        _ ≤ 1 / (V * E) := div_le_div_of_nonneg_right hm hVE.le
    have hprod : (∏ a : Edge k, 1 / (((s a).totient : ℝ) ^ 2)) = 1 / E ^ 2 := by
      dsimp [E, edgePhi]
      rw [← Finset.prod_pow, Finset.prod_div_distrib]
      simp
    rw [hprod]
    calc
      |yEdgeTerm Y y u s| = V * |edgeMu s| *
          |vectorMu (leftRequired u s) / vectorPhi (leftRequired u s) *
            extendedY Y y (leftRequired u s)| *
          |vectorMu (rightRequired u s) / vectorPhi (rightRequired u s) *
            extendedY Y y (rightRequired u s)| := by
        unfold yEdgeTerm
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hV]
      _ ≤ V * 1 * (1 / (V * E)) * (1 / (V * E)) := by
        gcongr
        exact abs_edgeMu_le_one s
      _ = (1 / V) * (1 / E ^ 2) := by field_simp

#print axioms abs_moebius_real_le_one
#print axioms abs_vectorMu_le_one
#print axioms abs_edgeMu_le_one
#print axioms diagonal_valid_of_required
#print axioms required_totients_pos
#print axioms abs_yEdgeTerm_le

end Maynard.CollisionBound
