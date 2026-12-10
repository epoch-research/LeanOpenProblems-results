import Submission.Proof.Work7.RowSeries

/-!
# Smooth window on the physical root interval

A single fixed nonnegative smooth weight, independent of any CRT origin or
sieve parameter. `cw` is the complex-valued Schwartz map used by the Poisson
formula. The same function in real-valued row budgets is `rw`.
-/
noncomputable section

set_option autoImplicit false

open MeasureTheory Finset
open scoped SchwartzMap FourierTransform ContDiff

namespace Smooth7

/-- A bump around `1/2` supported in `(1/4,3/4)` and equal to one on `[3/8,5/8]`. -/
def bump : ContDiffBump (1 / 2 : ℝ) := ⟨1/8, 1/4, by norm_num, by norm_num⟩

/-- Fixed real-valued Schwartz weight. -/
def rw : 𝓢(ℝ, ℝ) := bump.hasCompactSupport.toSchwartzMap bump.contDiff

/-- Its complexification, for Poisson summation. -/
def cw : 𝓢(ℝ, ℂ) := by
  let g (x : ℝ) := (bump x : ℂ)
  have hK : HasCompactSupport g :=
    bump.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hd : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp bump.contDiff
  exact hK.toSchwartzMap hd

@[simp] theorem rw_apply (x : ℝ) : rw x = bump x := rfl
@[simp] theorem cw_apply (x : ℝ) : cw x = (rw x : ℂ) := rfl

theorem rw_nonneg (x : ℝ) : 0 ≤ rw x := bump.nonneg
theorem rw_le_one (x : ℝ) : rw x ≤ 1 := bump.le_one

theorem rw_vanish (x : ℝ) (hx : x ∉ Set.Ioo (0 : ℝ) 1) : rw x = 0 := by
  apply bump.zero_of_le_dist
  change 1 / 4 ≤ dist x (1/2)
  rw [Real.dist_eq]
  have hu : x ≤ 0 ∨ 1 ≤ x := by simpa only [Set.mem_Ioo, not_and_or, not_lt] using hx
  cases hu with
  | inl h => rw [abs_of_nonpos (by linarith)]; linarith
  | inr h => rw [abs_of_nonneg (by linarith)]; linarith

theorem cw_vanish (x : ℝ) (hx : x ∉ Set.Ioo (0 : ℝ) 1) : cw x = 0 := by
  rw [cw_apply, rw_vanish x hx, Complex.ofReal_zero]

/-- Positive mass, also the zero mode of the complex weight. -/
def mass : ℝ := ∫ x : ℝ, rw x

theorem mass_pos : 0 < mass := bump.integral_pos

@[simp] theorem integral_cw : ∫ x : ℝ, cw x = (mass : ℂ) := by
  simp only [cw_apply, integral_complex_ofReal, mass]

@[simp] theorem fourier_cw_zero : (𝓕 cw) 0 = (mass : ℂ) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  simpa only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul] using integral_cw

/-- The physical smooth count attached to the divisibility row `d ∣ A+n`. -/
def rowMass (A : ℤ) (X d : ℕ) : ℝ := ∑ n ∈ Cof13.row A X d, rw ((n:ℝ)/X)

theorem rowMass_nonneg (A : ℤ) (X d : ℕ) : 0 ≤ rowMass A X d :=
  sum_nonneg fun _ _ => rw_nonneg _

theorem rowMass_le_card (A : ℤ) (X d : ℕ) : rowMass A X d ≤ (Cof13.row A X d).card := by
  simpa only [rowMass, sum_const, nsmul_eq_mul, mul_one] using
    (sum_le_sum (s := Cof13.row A X d) (f := fun n : ℕ => rw ((n:ℝ)/X))
      (g := fun _ => (1 : ℝ)) fun _ _ => rw_le_one _)

theorem rowMass_eq_tsum (b : ℤ) {X d : ℕ} (hX : 0 < X) (hd : 0 < d) :
    (rowMass (-b) X d : ℂ) = ∑' j : ℤ, cw (((b : ℝ) + (d : ℝ)*j)/X) := by
  rw [← sum_row_eq_tsum hX hd b cw cw_vanish]
  simp only [cw_apply, rowMass, Complex.ofReal_sum]

theorem rowMass_eq_tsum_of_label {A b : ℤ} {X d : ℕ} (hX : 0 < X) (hd : 0 < d)
    (hb : (d : ℤ) ∣ A + b) :
    (rowMass A X d : ℂ) = ∑' j : ℤ, cw (((b : ℝ) + (d : ℝ)*j)/X) := by
  have H : Cof13.row A X d = Cof13.row (-b) X d := by
    apply row_eq_of_dvd_iff_modEq
    intro n
    rw [Int.modEq_comm, Int.modEq_iff_dvd]
    have h0 : A + n = (n-b) + (A+b) := by ring
    rw [h0, dvd_add_left hb]
  have hM : rowMass A X d = rowMass (-b) X d := by simp only [rowMass, H]
  rw [hM]; exact rowMass_eq_tsum b hX hd

end Smooth7
