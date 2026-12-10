import Submission.Proof.CoreGrid
import Mathlib.Analysis.SpecificLimits.Basic

/-! Closed-form versions of the derived bin bills and finite geometric-series
estimates. The coefficient 256 comes from the locally rebuilt cycle closure. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace SquareCore
open Finset SimpleGraph Balance713
open scoped Classical
universe u
attribute [local instance] Classical.propDecidable
noncomputable section

theorem square_rpow {x : ℝ} (hx : 0 < x) (p : ℝ) : (x^2)^p = x^(2*p) := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]
  norm_num

/-- Generic mixed-term algebra, before substituting the C6/C8 exponents. -/
theorem mixed_term_algebra {s D m δ z : ℝ}
    (hs : 0 < s) (hD : 0 < D) (hm : 0 < m) (hδ : 0 < δ) (hz : 0 < z)
    (x y c : ℝ) :
    (s^2*(m*z/s)) * (c*(D*s)^x*(D*s^2/(m*δ*z^2))^y) =
      m^(1-y)*D^(x+y)*δ^(-y)*c*(s^2)^((1+x)/2+y)*z^(1-2*y) := by
  rw [Real.mul_rpow hD.le hs.le,
    Real.div_rpow (mul_nonneg hD.le (sq_nonneg s)) (mul_nonneg (mul_nonneg hm.le hδ.le) (sq_nonneg z)),
    Real.mul_rpow hD.le (sq_nonneg s),
    Real.mul_rpow (mul_nonneg hm.le hδ.le) (sq_nonneg z),
    Real.mul_rpow hm.le hδ.le,
    square_rpow hs y, square_rpow hz y, square_rpow hs ((1+x)/2+y),
    Real.rpow_sub hm, Real.rpow_one, Real.rpow_add hD, Real.rpow_neg hδ.le,
    Real.rpow_sub hz, Real.rpow_one]
  rw [show 2*((1+x)/2+y) = (1+x)+2*y by ring,
    Real.rpow_add hs (1+x) (2*y),Real.rpow_add hs 1 x,Real.rpow_one]
  field_simp [ne_of_gt hs, ne_of_gt (Real.rpow_pos_of_pos hm y),
    ne_of_gt (Real.rpow_pos_of_pos hδ y),ne_of_gt (Real.rpow_pos_of_pos hz (2*y))]
  <;> ring

def expanded6 (n D k R z : ℝ) (f : ℕ) : ℝ := Sampling.Q f * 256 *
  ((2*k)^(1/3:ℝ)*D^(4/3:ℝ)*(delta R)^(-(2/3:ℝ))*(10:ℝ)^(1/3:ℝ)*n^(3/2:ℝ)*z^(-(1/3:ℝ))
    + 2*k*D*z*n + D*(delta R)⁻¹*10*n^(3/2:ℝ)/z)

def expanded8 (n D k R z : ℝ) (f : ℕ) : ℝ := Sampling.Q f * 256 *
  ((2*k)^(1/2:ℝ)*D^(5/4:ℝ)*(delta R)^(-(1/2:ℝ))*(10:ℝ)^(1/4:ℝ)*n^(11/8:ℝ)
    + 2*k*D*z*n + D*(delta R)⁻¹*10*n^(3/2:ℝ)/z)

variable {V : Type u} [Fintype V]
namespace Input
variable {G B : SimpleGraph V} {w : SquareWeight G} {t : Sym2 V → ℝ}
    {D k σ θ d : ℝ} {a0 : Sym2 V → ℝ} (I : Input G B w t D k σ θ d a0)
include I

theorem scale_eq_rpow : scale V = (Fintype.card V : ℝ)^(3/2:ℝ) := by
  have hn : (0:ℝ) < Fintype.card V := by exact_mod_cast I.order_pos
  unfold scale sqrtOrder
  rw [Real.sqrt_eq_rpow]
  calc
    _ = (Fintype.card V : ℝ)^(1:ℝ)*(Fintype.card V : ℝ)^(1/2:ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hn]; norm_num

theorem bin_linear_term (z : ℝ) :
    (Fintype.card V : ℝ)*(2*k*z/sqrtOrder V)*(D*sqrtOrder V) =
      2*k*D*z*(Fintype.card V : ℝ) := by
  field_simp [ne_of_gt I.sqrt_pos]
  <;> ring

theorem bin_reciprocal_term {R z : ℝ} (hR : 320 ≤ R) (hz : 0 < z) :
    (Fintype.card V : ℝ)*(2*k*z/sqrtOrder V)*(10*partnerBound V D k R z) =
      D*(delta R)⁻¹*10*(Fintype.card V : ℝ)^(3/2:ℝ)/z := by
  rw [← I.scale_eq_rpow]
  unfold scale partnerBound
  rw [← I.sqrt_sq]
  field_simp [ne_of_gt I.sqrt_pos,ne_of_gt I.k_pos,ne_of_gt (delta_pos hR),ne_of_gt hz]
  <;> ring

theorem binBill_eq_expanded6 {R z : ℝ} (hR : 320 ≤ R) (hz : 0 < z) (f : ℕ) :
    binBill V D k R z f false = expanded6 (Fintype.card V) D k R z f := by
  let n : ℝ := Fintype.card V
  let s := sqrtOrder V
  have hm := mixed_term_algebra (m := 2*k) I.sqrt_pos I.D_pos (mul_pos (by norm_num) I.k_pos)
    (delta_pos hR) hz (2/3) (2/3) ((10:ℝ)^(1/3:ℝ))
  norm_num only [show (1-(2/3:ℝ))=1/3 by ring, show (2/3:ℝ)+2/3=4/3 by ring,
    show ((1+(2/3:ℝ))/2+2/3)=3/2 by ring, show (1-2*(2/3:ℝ))= -(1/3) by ring] at hm
  rw [I.sqrt_sq] at hm
  change n*(2*k*z/s)*(10^(1/3:ℝ)*(D*s)^(2/3:ℝ)*(partnerBound V D k R z)^(2/3:ℝ)) = _ at hm
  unfold binBill anchorCost expanded6
  simp only [Bool.false_eq_true,if_false]
  calc
    _ = Sampling.Q f*256 *
      (n*(2*k*z/s)*(10^(1/3:ℝ)*(D*s)^(2/3:ℝ)*(partnerBound V D k R z)^(2/3:ℝ)) +
       n*(2*k*z/s)*(D*s) + n*(2*k*z/s)*(10*partnerBound V D k R z)) := by dsimp [n,s]; ring
    _ = _ := by rw [hm,I.bin_linear_term,I.bin_reciprocal_term hR hz]

theorem binBill_eq_expanded8 {R z : ℝ} (hR : 320 ≤ R) (hz : 0 < z) (f : ℕ) :
    binBill V D k R z f true = expanded8 (Fintype.card V) D k R z f := by
  let n : ℝ := Fintype.card V
  let s := sqrtOrder V
  have hm := mixed_term_algebra (m := 2*k) I.sqrt_pos I.D_pos (mul_pos (by norm_num) I.k_pos)
    (delta_pos hR) hz (3/4) (1/2) ((10:ℝ)^(1/4:ℝ))
  norm_num only [show (1-(1/2:ℝ))=1/2 by ring, show (3/4:ℝ)+1/2=5/4 by ring,
    show ((1+(3/4:ℝ))/2+1/2)=11/8 by ring, show (1-2*(1/2:ℝ))=0 by ring, Real.rpow_zero,mul_one] at hm
  rw [I.sqrt_sq] at hm
  change n*(2*k*z/s)*(10^(1/4:ℝ)*(D*s)^(3/4:ℝ)*(partnerBound V D k R z)^(1/2:ℝ)) = _ at hm
  unfold binBill anchorCost expanded8
  simp only [if_true]
  calc
    _ = Sampling.Q f*256 *
      (n*(2*k*z/s)*(10^(1/4:ℝ)*(D*s)^(3/4:ℝ)*(partnerBound V D k R z)^(1/2:ℝ)) +
       n*(2*k*z/s)*(D*s) + n*(2*k*z/s)*(10*partnerBound V D k R z)) := by dsimp [n,s]; ring
    _ = _ := by rw [hm,I.bin_linear_term,I.bin_reciprocal_term hR hz]
end Input

end
end SquareCore
