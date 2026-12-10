import Submission.Proof.KlooBox57Completion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # The one-dimensional price of an affine interval

The test counts indices `0 ≤ i < L` mapping to a given residue, so definitions
and transform identities still work with wraparound and even repetitions.
A translation changes only the phase, and a unit step permutes the frequencies.
For the logarithmic bound we use a geometric sum, Jordan's sine inequality on
the nearer half of the circle, and the harmonic-sum estimate.
-/

namespace Erdos970.Research.Sheet57.Curtain

open Finset

noncomputable section

variable {q : ℕ} [NeZero q]

/-- Multiplicity at `x` in the progression `a + d*i`, `0 ≤ i < L`. -/
def apWeight (a d : ZMod q) (L : ℕ) (x : ZMod q) : ℂ :=
  ∑ i ∈ range L, if a + d * (i : ZMod q) = x then 1 else 0

/-- Unnormalized finite geometric sum at the positive frequency `r`. -/
def intervalKernel (L : ℕ) (r : ZMod q) : ℂ :=
  ∑ i ∈ range L, (ZMod.stdAddChar r) ^ i

/-- Exact normalized ℓ¹ price, with the zero frequency included. -/
def intervalPrice (q L : ℕ) [NeZero q] : ℝ :=
  ∑ r : ZMod q, ‖intervalKernel L r‖ / q

theorem intervalPrice_nonneg (q L : ℕ) [NeZero q] : 0 ≤ intervalPrice q L :=
  sum_nonneg fun _ _ ↦ by positivity

@[simp] theorem intervalKernel_zero (L : ℕ) :
    intervalKernel L (0 : ZMod q) = (L : ℂ) := by simp [intervalKernel]

/-- Closed geometric-series form away from the origin. -/
theorem intervalKernel_eq_div (L : ℕ) {r : ZMod q} (hr : r ≠ 0) :
    intervalKernel L r = (ZMod.stdAddChar r ^ L - 1) / (ZMod.stdAddChar r - 1) := by
  apply geom_sum_eq
  intro h
  apply hr
  exact ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one ZMod.stdAddChar).symm)

private theorem char_norm (r : ZMod q) : ‖ZMod.stdAddChar r‖ = 1 := Circle.norm_coe _

/-- The phase, dilation and normalization in the transform of an affine interval. -/
theorem coeff_apWeight (a d : ZMod q) (L : ℕ) (k : ZMod q) :
    coeff (apWeight a d L) k =
      (q : ℂ)⁻¹ * (ZMod.stdAddChar (-(a * k)) * intervalKernel L (-(d * k))) := by
  classical
  rw [coeff, ZMod.dft_apply]
  congr 1
  simp only [smul_eq_mul, apWeight, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, if_true]
  rw [intervalKernel, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  ring

@[simp] theorem coeff_apWeight_zero (a d : ZMod q) (L : ℕ) :
    coeff (apWeight a d L) 0 = (L : ℂ) / q := by
  simp [coeff_apWeight, div_eq_inv_mul]

/-- No injectivity of the progression itself is needed for this identity. -/
theorem fourierL1_apWeight (a d : ZMod q) (L : ℕ) (hd : IsUnit d) :
    fourierL1 (apWeight a d L) = intervalPrice q L := by
  rcases hd with ⟨u, rfl⟩
  unfold fourierL1 intervalPrice
  simp only [coeff_apWeight, norm_mul, norm_inv, Complex.norm_natCast, char_norm, one_mul,
    div_eq_inv_mul]
  exact Fintype.sum_equiv (u.mulLeft.trans (Equiv.neg _)) _ _ fun _ ↦ rfl

private theorem norm_kernel_neg (L : ℕ) (r : ZMod q) :
    ‖intervalKernel L (-r)‖ = ‖intervalKernel L r‖ := by
  have hc : ZMod.stdAddChar (-r) = (starRingEnd ℂ) (ZMod.stdAddChar r) := by
    rw [AddChar.map_neg_eq_inv]
    exact Circle.coe_inv_eq_conj (ZMod.toCircle r)
  rw [← Complex.norm_conj (intervalKernel L r)]
  simp only [intervalKernel, hc, map_sum, map_pow]

private theorem kernel_times_chord (L : ℕ) (r : ZMod q) :
    ‖intervalKernel L r‖ * ‖ZMod.stdAddChar r - 1‖ ≤ 2 := by
  rw [← norm_mul, intervalKernel, geom_sum_mul]
  calc
    _ ≤ ‖ZMod.stdAddChar r ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le ..
    _ = 2 := by rw [norm_pow, char_norm, one_pow, norm_one]; norm_num

/-- On the first half of the circle Jordan's inequality gives a chord of length
at least `4 * r.val / q`. The numerator of the geometric sum is at most two. -/
private theorem kernel_half_le (L : ℕ) (r : ZMod q) (hr : r ≠ 0) (hh : 2 * r.val ≤ q) :
    ‖intervalKernel L r‖ / q ≤ (r.val : ℝ)⁻¹ / 2 := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hv : 0 < (r.val : ℝ) := by exact_mod_cast ZMod.val_pos.mpr hr
  let t : ℝ := (r.val : ℝ) / q
  have ht : 2 * t ≤ 1 := by
    dsimp [t]
    rw [← mul_div_assoc, div_le_one hq]
    exact_mod_cast hh
  have hs := Real.le_sin_mul (x := 2 * t) (by dsimp [t]; positivity) ht
  rw [show Real.pi / 2 * (2 * t) = Real.pi * t by ring] at hs
  have hc : 4 * t ≤ ‖ZMod.stdAddChar r - 1‖ := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_eq_circleExp, Circle.coe_exp, mul_comm _ Complex.I,
      Complex.norm_exp_I_mul_ofReal_sub_one]
    change 4 * t ≤ ‖2 * Real.sin (2 * Real.pi * t / 2)‖
    rw [show 2 * Real.pi * t / 2 = Real.pi * t by ring, Real.norm_eq_abs]
    exact (by linarith : 4 * t ≤ 2 * Real.sin (Real.pi * t)).trans (le_abs_self _)
  have h := (mul_le_mul_of_nonneg_left hc (norm_nonneg (intervalKernel L r))).trans
    (kernel_times_chord L r)
  dsimp [t] at h
  field_simp at h ⊢
  linarith

/-- A two-sided harmonic majorant; negation handles the other half without
any parity exception, including the possible midpoint frequency. -/
private theorem kernel_offzero_le (L : ℕ) (r : ZMod q) (hr : r ≠ 0) :
    ‖intervalKernel L r‖ / q ≤ ((r.val : ℝ)⁻¹ + ((-r).val : ℝ)⁻¹) / 2 := by
  by_cases h : 2 * r.val ≤ q
  · have h' := kernel_half_le L r hr h
    have : 0 ≤ ((-r).val : ℝ)⁻¹ := by positivity
    linarith
  · have hh : 2 * (-r).val ≤ q := by rw [ZMod.neg_val, if_neg hr]; omega
    have h' := kernel_half_le L (-r) (neg_ne_zero.mpr hr) hh
    rw [norm_kernel_neg] at h'
    have : 0 ≤ (r.val : ℝ)⁻¹ := by positivity
    linarith

private theorem sum_inv_val_le_harmonic :
    ∑ r : ZMod q, (r.val : ℝ)⁻¹ ≤ (harmonic q : ℝ) := by
  classical
  calc
    _ = ∑ r ∈ univ.erase (0 : ZMod q), (r.val : ℝ)⁻¹ :=
      (sum_erase univ (f := fun r : ZMod q ↦ (r.val : ℝ)⁻¹) (by simp)).symm
    _ = ∑ i ∈ (univ.erase (0 : ZMod q)).image ZMod.val, (i : ℝ)⁻¹ :=
      (sum_image (f := fun i : ℕ ↦ (i : ℝ)⁻¹) (ZMod.val_injective q).injOn).symm
    _ ≤ ∑ i ∈ Icc 1 q, (i : ℝ)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ by positivity)
      intro i hi
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hi
      exact mem_Icc.mpr ⟨ZMod.val_pos.mpr (ne_of_mem_erase hr), r.val_le⟩
    _ = _ := by simp [harmonic_eq_sum_Icc]

/-- The zero mode costs `L/q`; the total remaining price is at most `1+log q`.
This estimate holds even if `L > q`. -/
theorem intervalPrice_le (q L : ℕ) [NeZero q] :
    intervalPrice q L ≤ (L : ℝ) / q + 1 + Real.log q := by
  classical
  let v (r : ZMod q) : ℝ := (r.val : ℝ)⁻¹
  have hn : (∑ r, v (-r)) = ∑ r, v r := Equiv.sum_comp (Equiv.neg _) v
  have he : (∑ r, (v r + v (-r)) / 2) = ∑ r, v r := by
    rw [← sum_div, sum_add_distrib, hn]; ring
  have hoff : (∑ r ∈ univ.erase (0 : ZMod q), ‖intervalKernel L r‖ / q) ≤ ∑ r, v r := by
    calc
      _ ≤ ∑ r ∈ univ.erase (0 : ZMod q), (v r + v (-r)) / 2 :=
        sum_le_sum fun r hr ↦ kernel_offzero_le L r (ne_of_mem_erase hr)
      _ = ∑ r, (v r + v (-r)) / 2 := sum_erase univ (by simp [v])
      _ = _ := he
  rw [intervalPrice, ← sum_erase_add univ _ (mem_univ (0 : ZMod q)), intervalKernel_zero,
    Complex.norm_natCast]
  have hv : (∑ r, v r) ≤ (harmonic q : ℝ) := sum_inv_val_le_harmonic
  linarith [harmonic_le_one_add_log q]

/-- A length-independent price for intervals of length at most `q`. -/
theorem intervalPrice_le_log (q L : ℕ) [NeZero q] (hL : L ≤ q) :
    intervalPrice q L ≤ 2 + Real.log q := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have h : (L : ℝ) / q ≤ 1 := (div_le_one hq).mpr (by exact_mod_cast hL)
  linarith [intervalPrice_le q L]

end

end Erdos970.Research.Sheet57.Curtain
