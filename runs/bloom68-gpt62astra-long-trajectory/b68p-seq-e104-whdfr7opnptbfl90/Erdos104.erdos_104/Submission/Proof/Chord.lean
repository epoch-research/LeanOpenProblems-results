import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # The polynomial of a pair of pins

For distinct pins at distance at most two, the two linear factors of `chord`
correspond to the two orientations of the chord. Their roots are precisely the
common unit-circle centers; the factors coincide in the diameter case.
-/

namespace Audit104.PairRoots

open Polynomial
open scoped ComplexConjugate

noncomputable section

/-- The monic quadratic associated to an unordered pair of complex pins. -/
def chord (a b : ℂ) : ℂ[X] :=
  (X - C a) * (X - C b) + C ((a - b) / (conj a - conj b))

private lemma degree_C_lt_pair (a b c : ℂ) :
    (C c).degree < ((X - C a) * (X - C b)).degree := by
  refine degree_C_le.trans_lt ?_
  rw [degree_mul, degree_X_sub_C, degree_X_sub_C]
  decide

theorem chord_monic (a b : ℂ) : (chord a b).Monic :=
  ((monic_X_sub_C a).mul (monic_X_sub_C b)).add_of_left (degree_C_lt_pair a b _)

theorem chord_ne_zero (a b : ℂ) : chord a b ≠ 0 := (chord_monic a b).ne_zero

@[simp] theorem natDegree_chord (a b : ℂ) : (chord a b).natDegree = 2 := by
  rw [chord, natDegree_add_eq_left_of_degree_lt (degree_C_lt_pair a b _),
    natDegree_mul (X_sub_C_ne_zero a) (X_sub_C_ne_zero b), natDegree_X_sub_C, natDegree_X_sub_C]

theorem chord_symm (a b : ℂ) : chord a b = chord b a := by
  unfold chord
  rw [mul_comm (X - C a), ← neg_sub b a, ← neg_sub (conj b) (conj a), neg_div_neg_eq]

private lemma mul_conj_sub_of_unit {a z : ℂ} (h : ‖a - z‖ = 1) :
    (z - a) * (conj z - conj a) = 1 := by
  rw [← map_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_sub_rev z, h]
  norm_num

/-- Eliminate `conj z` between the two unit-circle equations. -/
theorem isRoot_chord_of_unit {a b z : ℂ} (hab : a ≠ b) (ha : ‖a - z‖ = 1)
    (hb : ‖b - z‖ = 1) : (chord a b).IsRoot z := by
  have hden : conj a - conj b ≠ 0 := sub_ne_zero.mpr ((starRingEnd ℂ).injective.ne hab)
  simp only [chord, IsRoot, eval_add, eval_mul, eval_sub, eval_X, eval_C]
  field_simp [hden]
  linear_combination (z - a) * mul_conj_sub_of_unit hb - (z - b) * mul_conj_sub_of_unit ha

/-- The center on the left of the oriented chord from `a` to `b` (for distinct
pins at distance at most two). In the unit direction `(b-a)/d`, the displacement
from `a` has real and imaginary coordinates `d/2` and `√(1-(d/2)^2)`. -/
def center (a b : ℂ) : ℂ :=
  let d := ‖b - a‖
  a + (b - a) / (d : ℂ) * ⟨d / 2, Real.sqrt (1 - (d / 2) ^ 2)⟩

theorem center_add_swap (a b : ℂ) : center a b + center b a = a + b := by
  unfold center
  rw [norm_sub_rev a b, ← neg_sub b a]
  ring

/-- Both pins lie on the unit circle about the constructed center. -/
theorem center_unit {a b : ℂ} (hab : a ≠ b) (hd : ‖a - b‖ ≤ 2) :
    ‖a - center a b‖ = 1 ∧ ‖b - center a b‖ = 1 := by
  let d := ‖b - a‖
  let u := (b - a) / (d : ℂ)
  let w : ℂ := ⟨d / 2, Real.sqrt (1 - (d / 2) ^ 2)⟩
  have hd₀ : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  have hd₂ : d ≤ 2 := (norm_sub_rev b a).le.trans hd
  have hu : ‖u‖ = 1 := by
    simp only [u, Complex.norm_div, Complex.norm_of_nonneg hd₀.le]
    exact div_self hd₀.ne'
  have hud : u * (d : ℂ) = b - a := div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd₀.ne')
  have hw : ‖w‖ = 1 := by
    have hs : 0 ≤ 1 - (d / 2) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hd₂) (show 0 ≤ 2 + d by linarith)]
    rw [Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt ((d / 2) * (d / 2) + Real.sqrt _ * Real.sqrt _) = 1
    rw [Real.mul_self_sqrt hs, ← sq, add_sub_cancel, Real.sqrt_one]
  have href : (d : ℂ) - w = conj w := by
    apply Complex.ext <;> simp [w]
    ring
  change ‖a - (a + u * w)‖ = 1 ∧ ‖b - (a + u * w)‖ = 1
  constructor
  · simp [Complex.norm_mul, hu, hw]
  · have h : b - (a + u * w) = u * conj w := by
      rw [← href, mul_sub, hud]
      ring
    rw [h, Complex.norm_mul, hu, Complex.norm_conj, hw, one_mul]

/-- The two orientations give the linear factors, with no separate convention
needed for a diameter. -/
theorem chord_factor {a b : ℂ} (hab : a ≠ b) (hd : ‖a - b‖ ≤ 2) :
    chord a b = (X - C (center a b)) * (X - C (center b a)) := by
  let x := center a b
  let y := center b a
  have hsum : x + y = a + b := center_add_swap a b
  obtain ⟨ha, hb⟩ := center_unit hab hd
  have hx : (x - a) * (x - b) + (a - b) / (conj a - conj b) = 0 := by
    simpa only [chord, IsRoot, eval_add, eval_mul, eval_sub, eval_X, eval_C, x] using
      isRoot_chord_of_unit hab ha hb
  have hprod : a * b + (a - b) / (conj a - conj b) = x * y := by
    linear_combination hx - x * hsum
  calc
    chord a b = X ^ 2 - C (a + b) * X + C (a * b + (a - b) / (conj a - conj b)) := by
      simp only [chord, map_add, map_mul]; ring
    _ = (X - C x) * (X - C y) := by rw [← hsum, hprod, map_add, map_mul]; ring

/-- The geometric description of the roots is exact for eligible pairs. -/
theorem isRoot_chord_iff {a b : ℂ} (hab : a ≠ b) (hd : ‖a - b‖ ≤ 2) (z : ℂ) :
    (chord a b).IsRoot z ↔ ‖a - z‖ = 1 ∧ ‖b - z‖ = 1 := by
  constructor
  · intro hz
    simp only [chord_factor hab hd, IsRoot, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero,
      sub_eq_zero] at hz
    rcases hz with rfl | rfl
    · exact center_unit hab hd
    · exact (center_unit hab.symm ((norm_sub_rev b a).le.trans hd)).symm
  · rintro ⟨ha, hb⟩
    exact isRoot_chord_of_unit hab ha hb

/-- The two candidate centers coincide exactly when the chord is a diameter. -/
theorem center_eq_swap_iff {a b : ℂ} (hab : a ≠ b) (hd : ‖a - b‖ ≤ 2) :
    center a b = center b a ↔ ‖a - b‖ = 2 := by
  constructor
  · intro he
    have hsum := center_add_swap a b
    rw [← he] at hsum
    have hdiff : a - b = 2 * (a - center a b) := by linear_combination hsum
    rw [hdiff, Complex.norm_mul, Complex.norm_two, (center_unit hab hd).1, mul_one]
  · intro h
    have hw : (⟨(2 : ℝ) / 2, Real.sqrt (1 - ((2 : ℝ) / 2) ^ 2)⟩ : ℂ) = 1 := by
      apply Complex.ext <;> norm_num
    simp only [center, h, (norm_sub_rev b a).trans h, hw, Complex.ofReal_ofNat, mul_one]
    ring

/-- A common unit-circle center has multiplicity one, or two for a diameter;
all other points have multiplicity zero. -/
theorem rootMultiplicity_chord {a b : ℂ} (hab : a ≠ b) (hd : ‖a - b‖ ≤ 2) (z : ℂ) :
    (chord a b).rootMultiplicity z =
      if ‖a - z‖ = 1 ∧ ‖b - z‖ = 1 then (if ‖a - b‖ = 2 then 2 else 1) else 0 := by
  classical
  simp only [← isRoot_chord_iff hab hd z, chord_factor hab hd, ← center_eq_swap_iff hab hd,
    IsRoot, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero]
  rw [rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C]
  by_cases ha : z = center a b <;> by_cases hb : z = center b a <;> simp_all
  exact Ne.symm ha

end

end Audit104.PairRoots
