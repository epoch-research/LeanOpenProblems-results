import Submission.ZFourProg

/-!
# Fourier inversion of the interval count

Orthogonality detects the index congruence.  Centering removes exactly the
zero frequency; translating the progression changes the coefficients by
unit phases independent of the residue `b` being tested.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Zip.Four
open Finset ZMod

section Interval
variable {p : ℕ} [NeZero p]

/-- Coefficient of the positive interval `1, …, N` at frequency `a`. -/
def coeff (N : ℕ) (a : ZMod p) : ℂ :=
  (∑ j ∈ Ioc 0 N, stdAddChar (-a) ^ j) / p

private lemma orth (d : ZMod p) (j : ℕ) :
    (if (j : ZMod p) = d then (1:ℂ) else 0) =
      ∑ a : ZMod p, stdAddChar (-a) ^ j * stdAddChar (a*d) / p := by
  have h (a : ZMod p) : stdAddChar (-a) ^ j * stdAddChar (a*d) =
      stdAddChar (a * (d - (j : ZMod p))) := by
    rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul, nsmul_eq_mul]
    congr 1
    ring
  simp_rw [h]
  rw [← sum_div, AddChar.sum_mulShift _ (isPrimitive_stdAddChar p), ZMod.card]
  by_cases hj : (j : ZMod p) = d
  · simp [hj, show (p:ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne p)]
  · simp [sub_eq_zero, hj, Ne.symm hj]

private lemma count_sum (N : ℕ) (d : ZMod p) :
    (countMod N d.val p : ℂ) =
      ∑ j ∈ Ioc 0 N, if (j : ZMod p) = d then (1:ℂ) else 0 := by
  simp only [countMod, seg, Nat.floor_natCast, Complex.ofReal_natCast,
    ← intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, sub_eq_zero,
    natCast_zmod_val, ← sum_filter, sum_const, Nat.smul_one_eq_cast]

/-- Fourier expansion of the centered count, before translating the index. -/
lemma interval_inv (N : ℕ) (d : ZMod p) :
    ((countMod N d.val p - (N:ℝ)/p : ℝ) : ℂ) =
      ∑ a ∈ univ.erase (0:ZMod p), coeff N a * stdAddChar (a*d) := by
  have h : (countMod N d.val p : ℂ) =
      ∑ a : ZMod p, coeff N a * stdAddChar (a*d) := by
    rw [count_sum]
    simp_rw [orth]
    rw [sum_comm]
    simp only [coeff, div_mul_eq_mul_div, sum_mul, sum_div]
  rw [Complex.ofReal_sub, h, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_natCast, sum_erase_eq_sub (mem_univ _)]
  simp [coeff]

/-- Translation phase absorbed into the coefficient. -/
def wave (N m : ℕ) (r : ℤ) (a : ZMod p) : ℂ :=
  coeff N a * stdAddChar (a * (m:ZMod p)⁻¹ * (-(r:ZMod p)))

end Interval

lemma disc_inv (x : ℝ) (u : ℤ) {m p b : ℕ} [Fact p.Prime] (hm : 0 < m)
    (hc : ¬p ∣ m) (hb : b < p) :
    (disc x u m p b : ℂ) = ∑ a ∈ univ.erase (0:ZMod p),
      wave (len x u m) m (rem u m) a * stdAddChar (a * (m:ZMod p)⁻¹ * (b:ZMod p)) := by
  rw [disc_residue x u hm hc hb, interval_inv]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [wave, mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  ring

end E970.Zip.Four
