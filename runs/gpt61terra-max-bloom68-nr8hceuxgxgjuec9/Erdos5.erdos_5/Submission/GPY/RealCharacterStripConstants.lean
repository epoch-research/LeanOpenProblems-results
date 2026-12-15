import Submission.GPY.PrincipalNearPole

/-!
# Constants for a zero-free strip in terms of `L(1,χ)`

For a nonprincipal character with `‖L(1,χ)‖ ≥ lval > 0`, a small disk
about 1 is controlled by a derivative bound.  Outside that disk the 3-4-1
inequality and the principal-character pole bound apply.  The constants
below make both arguments compatible, and the resulting width has inverse
`O((log M)^12 / lval)`.  This file is only real algebra.
-/

open Complex Real Set Filter
open scoped Topology
set_option maxHeartbeats 10000000
namespace GPY.RealCharacterStripConstants
open GPY.ZetaZeroFreeConstants

/-- The height separating the small disk from the 3-4-1 argument. -/
noncomputable def smallHeight (L lval : ℝ) : ℝ :=
  lval / (8 * (1 + zetaD) * L ^ 2)

/-- Width of a strip controlled by a lower bound `lval` for `‖L(1,χ)‖`. -/
noncomputable def valueStripWidth (A L lval : ℝ) : ℝ :=
  (2 * zetaK A * L ^ 10 * (1 + (smallHeight L lval)⁻¹))⁻¹

/-- Coefficient in an inverse-width majorant. -/
noncomputable def valueStripConstant (A : ℝ) : ℝ :=
  2 * zetaK A * (1 + 8 * (1 + zetaD))

theorem smallHeight_pos (L lval : ℝ) (hL : 1 ≤ L) (hlval : 0 < lval) :
    0 < smallHeight L lval := by
  dsimp [smallHeight]
  have := zetaD_pos
  positivity

theorem smallHeight_le_quarter_log (L lval : ℝ) (hL : 1 ≤ L)
    (hlval : 0 < lval) (hlval1 : lval ≤ 1) :
    smallHeight L lval ≤ 1 / (4 * L) := by
  have hLp : 0 < L := by linarith
  have hD := zetaD_pos
  dsimp [smallHeight]
  apply (div_le_div_iff₀ (by positivity : 0 < 8 * (1 + zetaD) * L ^ 2)
    (by positivity : 0 < 4 * L)).2
  nlinarith [mul_nonneg hD.le (sq_nonneg L), mul_nonneg (sub_nonneg.mpr hL) hLp.le]

theorem smallHeight_sq_mul_le (L lval : ℝ) (hL : 1 ≤ L) (hlval : 0 < lval) :
    smallHeight L lval * L ^ 2 ≤ lval / 8 := by
  have hLp : 0 < L := by linarith
  have hD := zetaD_pos
  have heq : smallHeight L lval * L ^ 2 = lval / (8 * (1 + zetaD)) := by
    dsimp [smallHeight]
    field_simp
  rw [heq]
  exact div_le_div_of_nonneg_left hlval.le (by norm_num) (by linarith)

theorem smallHeight_deriv_le (L lval : ℝ) (hL : 1 ≤ L) (hlval : 0 < lval) :
    zetaD * L ^ 2 * (2 * smallHeight L lval) ≤ lval / 4 := by
  have hLp : 0 < L := by linarith
  have hD := zetaD_pos
  have heq : zetaD * L ^ 2 * (2 * smallHeight L lval) =
      lval * zetaD / (4 * (1 + zetaD)) := by
    dsimp [smallHeight]
    field_simp
    <;> ring
  rw [heq]
  apply (div_le_div_iff₀ (by positivity : 0 < 4 * (1 + zetaD)) (by norm_num : (0 : ℝ) < 4)).2
  nlinarith

theorem valueStripWidth_pos (A L lval : ℝ) (hA : 0 ≤ A) (hL : 1 ≤ L) (hlval : 0 < lval) :
    0 < valueStripWidth A L lval := by
  have hK := zetaK_pos A hA
  have ht := smallHeight_pos L lval hL hlval
  dsimp [valueStripWidth]
  positivity

/-- The zero-free width is smaller than the auxiliary low-height radius. -/
theorem valueStripWidth_le_smallHeight (A L lval : ℝ)
    (hA : 0 ≤ A) (hL : 1 ≤ L) (hlval : 0 < lval) :
    valueStripWidth A L lval ≤ smallHeight L lval := by
  let τ := smallHeight L lval
  let K := zetaK A
  have ht : 0 < τ := smallHeight_pos L lval hL hlval
  have hK : 2 ≤ K := zetaK_ge_two A hA
  have hL10 : 1 ≤ L ^ 10 := one_le_pow₀ hL
  have hcoef : 1 ≤ 2 * K * L ^ 10 := by nlinarith
  have hti : 0 ≤ τ⁻¹ := inv_nonneg.mpr ht.le
  have hbig : τ⁻¹ ≤ 2 * K * L ^ 10 * (1 + τ⁻¹) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hcoef) (show 0 ≤ 1 + τ⁻¹ by positivity)]
  have hden : 0 < 2 * K * L ^ 10 * (1 + τ⁻¹) := by positivity
  change (2 * K * L ^ 10 * (1 + τ⁻¹))⁻¹ ≤ τ
  calc
    _ ≤ (τ⁻¹)⁻¹ := (inv_le_inv₀ hden (inv_pos.mpr ht)).2 hbig
    _ = τ := inv_inv τ

theorem valueStripWidth_le_quarter_log (A L lval : ℝ)
    (hA : 0 ≤ A) (hL : 1 ≤ L) (hlval : 0 < lval) (hlval1 : lval ≤ 1) :
    valueStripWidth A L lval ≤ 1 / (4 * L) :=
  (valueStripWidth_le_smallHeight A L lval hA hL hlval).trans
    (smallHeight_le_quarter_log L lval hL hlval hlval1)

theorem valueStripWidth_sq_mul_le (A L lval : ℝ)
    (hA : 0 ≤ A) (hL : 1 ≤ L) (hlval : 0 < lval) :
    valueStripWidth A L lval * L ^ 2 ≤ lval / 8 := by
  calc
    _ ≤ smallHeight L lval * L ^ 2 :=
      mul_le_mul_of_nonneg_right (valueStripWidth_le_smallHeight A L lval hA hL hlval) (sq_nonneg L)
    _ ≤ lval / 8 := smallHeight_sq_mul_le L lval hL hlval

/-- Algebraic 3-4-1 contradiction with a principal factor at height at least
`smallHeight L lval`. -/
theorem value_three_four_one_impossible (A L lval u v w : ℝ)
    (hA : 1 < A) (hL : 1 ≤ L) (hlval : 0 < lval)
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hw0 : 0 ≤ w)
    (hu : u ≤ A / valueStripWidth A L lval)
    (hv : v ≤ zetaE * valueStripWidth A L lval * L ^ 2)
    (hw : w ≤ zetaB * L ^ 2 * (1 + (smallHeight L lval)⁻¹))
    (hprod : 1 ≤ u ^ 3 * v ^ 4 * w) : False := by
  have hA0 : 0 ≤ A := by linarith
  have hKp := zetaK_pos A hA0
  have hwidth := valueStripWidth_pos A L lval hA0 hL hlval
  have hLp : 0 < L := by linarith
  have ht := smallHeight_pos L lval hL hlval
  have hB := zetaB_pos
  have hE := zetaE_pos
  have hupper : u ^ 3 * v ^ 4 * w ≤
      (A / valueStripWidth A L lval) ^ 3 * (zetaE * valueStripWidth A L lval * L ^ 2) ^ 4 *
        (zetaB * L ^ 2 * (1 + (smallHeight L lval)⁻¹)) := by
    gcongr
  have heq : (A / valueStripWidth A L lval) ^ 3 * (zetaE * valueStripWidth A L lval * L ^ 2) ^ 4 *
      (zetaB * L ^ 2 * (1 + (smallHeight L lval)⁻¹)) =
        (A ^ 3 * zetaB * zetaE ^ 4) / (2 * zetaK A) := by
    dsimp [valueStripWidth]
    have htden : 1 + (smallHeight L lval)⁻¹ ≠ 0 := by positivity
    field_simp
    <;> ring
  have hlt : (A ^ 3 * zetaB * zetaE ^ 4) / (2 * zetaK A) < 1 := by
    apply (div_lt_one (by positivity : 0 < 2 * zetaK A)).2
    dsimp [zetaK]
    have hnon : 0 ≤ A ^ 3 * zetaB * zetaE ^ 4 := by positivity
    nlinarith
  rw [heq] at hupper
  linarith

/-- The inverse width loses at most twelve logarithmic powers and one inverse
power of the value lower bound. -/
theorem valueStripWidth_inv_le (A L lval : ℝ)
    (hA : 0 ≤ A) (hL : 1 ≤ L) (hlval : 0 < lval) (hlval1 : lval ≤ 1) :
    (valueStripWidth A L lval)⁻¹ ≤ valueStripConstant A * L ^ 12 / lval := by
  have hLp : 0 < L := by linarith
  have hK := zetaK_pos A hA
  have hD := zetaD_pos
  have ht := smallHeight_pos L lval hL hlval
  have hτinv : (smallHeight L lval)⁻¹ = 8 * (1 + zetaD) * L ^ 2 / lval := by
    dsimp [smallHeight]
    field_simp
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hlvalbound : 1 ≤ L ^ 2 / lval := by
    apply (le_div_iff₀ hlval).2
    linarith
  have hinvbound : 1 + (smallHeight L lval)⁻¹ ≤
      (1 + 8 * (1 + zetaD)) * (L ^ 2 / lval) := by
    rw [hτinv]
    calc
      _ = 1 + 8 * (1 + zetaD) * (L ^ 2 / lval) := by ring
      _ ≤ (L ^ 2 / lval) + 8 * (1 + zetaD) * (L ^ 2 / lval) :=
        add_le_add_left hlvalbound _
      _ = _ := by ring
  have hcoef : 0 ≤ 2 * zetaK A * L ^ 10 := by positivity
  calc
    _ = 2 * zetaK A * L ^ 10 * (1 + (smallHeight L lval)⁻¹) := by
      dsimp [valueStripWidth]
      rw [inv_inv]
    _ ≤ (2 * zetaK A * L ^ 10) *
        ((1 + 8 * (1 + zetaD)) * (L ^ 2 / lval)) :=
      mul_le_mul_of_nonneg_left hinvbound hcoef
    _ = _ := by dsimp [valueStripConstant]; ring

#print axioms smallHeight_pos
#print axioms smallHeight_le_quarter_log
#print axioms smallHeight_deriv_le
#print axioms valueStripWidth_le_smallHeight
#print axioms value_three_four_one_impossible
#print axioms valueStripWidth_inv_le
end GPY.RealCharacterStripConstants
