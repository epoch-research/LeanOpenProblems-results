import Submission.GPY.MellinInversion
import Submission.GPY.DivisorExpansion

/-!
# Mellin inversion of the actual GPY weights

The actual GPY coefficients and divisor weight equal finite sums of the
inverse Mellin kernels proved in `MellinInversion`.  The integrals are
absolutely convergent for positive weight degree.  Exchanging the two
inverse transforms with the infinite lcm series and controlling the
resulting uniform asymptotics remain separate tasks.
-/

open Complex Filter Set MeasureTheory Asymptotics Real Finset
open scoped Topology BigOperators ArithmeticFunction.Moebius

namespace GPY.GpyMellin
open GPY.MellinLog GPY.Detector GPY.DivisorExpansion

/-- The inverse kernel gives the logarithmic coefficient below the cutoff. -/
theorem mellinInv_nat_ratio_le (m : ℕ) (hm : 0 < m) (c : ℝ) (hc : 0 < c)
    (R d : ℕ) (hR : 0 < R) (hd : 0 < d) (hdR : d ≤ R) :
    mellinInv c (fun s : ℂ => s⁻¹ ^ (m + 1)) ((d : ℝ) / (R : ℝ)) =
      (((Real.log ((R : ℝ) / (d : ℝ)) ^ m / (m.factorial : ℝ) : ℝ)) : ℂ) := by
  have hRr : 0 < (R : ℝ) := by exact_mod_cast hR
  have hdr : 0 < (d : ℝ) := by exact_mod_cast hd
  have hpos : 0 < (d : ℝ) / (R : ℝ) := div_pos hdr hRr
  have hle : (d : ℝ) / (R : ℝ) ≤ 1 := (div_le_one hRr).2 (by exact_mod_cast hdR)
  rw [mellinInv_inv_pow_eq m hm c hc hpos, if_pos hle]
  have hlog : -Real.log ((d : ℝ) / (R : ℝ)) = Real.log ((R : ℝ) / (d : ℝ)) := by
    rw [Real.log_div hdr.ne' hRr.ne', Real.log_div hRr.ne' hdr.ne']
    ring
  rw [hlog]

/-- Above the cutoff the inverse Mellin kernel vanishes. -/
theorem mellinInv_nat_ratio_gt (m : ℕ) (hm : 0 < m) (c : ℝ) (hc : 0 < c)
    (R d : ℕ) (hR : 0 < R) (hRd : R < d) :
    mellinInv c (fun s : ℂ => s⁻¹ ^ (m + 1)) ((d : ℝ) / (R : ℝ)) = 0 := by
  have hRr : 0 < (R : ℝ) := by exact_mod_cast hR
  have hdr : 0 < (d : ℝ) := by exact_mod_cast (lt_trans hR hRd)
  have hgt : 1 < (d : ℝ) / (R : ℝ) := (one_lt_div hRr).2 (by exact_mod_cast hRd)
  rw [mellinInv_inv_pow_eq m hm c hc (div_pos hdr hRr), if_neg (not_le_of_gt hgt)]

/-- Exact inverse Mellin formula for the GPY coefficient. -/
theorem gpyCoefficient_eq_mellinInv (R ell : ℕ) (S : Finset ℕ) (d : ℕ)
    (hR : 0 < R) (hd : 0 < d) (hdR : d ≤ R) (hdeg : 0 < S.card + ell)
    (c : ℝ) (hc : 0 < c) :
    (gpyCoefficient R ell S d : ℂ) = ((μ d : ℤ) : ℂ) *
      mellinInv c (fun s : ℂ => s⁻¹ ^ (S.card + ell + 1)) ((d : ℝ) / (R : ℝ)) := by
  rw [mellinInv_nat_ratio_le _ hdeg c hc R d hR hd hdR]
  unfold gpyCoefficient
  push_cast
  ring

/-- The actual GPY truncated weight is a finite sum of inverse Mellin
kernels; the cutoff at `d ≤ R` is exact. -/
theorem truncated_eq_mellinInv (R ell : ℕ) (S : Finset ℕ) (n : ℕ)
    (hR : 0 < R) (hdeg : 0 < S.card + ell) (c : ℝ) (hc : 0 < c) :
    (truncated R ell S n : ℂ) =
      ∑ d ∈ Finset.Icc 1 R,
        if d ∣ tupleProduct S n then ((μ d : ℤ) : ℂ) *
          mellinInv c (fun s : ℂ => s⁻¹ ^ (S.card + ell + 1)) ((d : ℝ) / (R : ℝ))
        else 0 := by
  classical
  rw [truncated_eq_divisorWeight]
  unfold divisorWeight
  push_cast
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hdiv : d ∣ tupleProduct S n
  · have hd' := Finset.mem_Icc.mp hd
    simp only [hdiv, if_true]
    exact gpyCoefficient_eq_mellinInv R ell S d hR (by omega) hd'.2 hdeg c hc
  · simp [hdiv]

#print axioms mellinInv_nat_ratio_le
#print axioms mellinInv_nat_ratio_gt
#print axioms gpyCoefficient_eq_mellinInv
#print axioms truncated_eq_mellinInv
end GPY.GpyMellin
