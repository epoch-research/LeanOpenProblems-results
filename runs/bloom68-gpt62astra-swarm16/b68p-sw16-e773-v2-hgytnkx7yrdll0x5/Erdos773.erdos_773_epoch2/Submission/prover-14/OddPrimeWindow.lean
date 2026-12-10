import Submission.OddPrimeWindowDFT

/-! # Normalized twisted box law for the index-two change of coordinates

`mean_eq_twists` uses an enclosing square. `compact_mean_eq_twists` instead
uses support on that square and sums the flat tests over all of `ℤ²`, ready
for finite-shift averaging there. No shift takes place modulo the DFT period.
The positive sign of the twists is the positive synthesis sign. The single
normalizing ratio is `relativeScale L R S = L² / ((2R+1)(2S+1))`.
-/

noncomputable section
namespace Erdos773.OddPrimeWindow
open Finset

/-- Inverse transpose of `(t,h) ↦ (t+h,t−h)` acting on a real frequency. -/
def pullFreq (η : ℝ × ℝ) : ℝ × ℝ := ((η.1+η.2)/2, (η.1-η.2)/2)

theorem twist_original (η : ℝ × ℝ) (v : Point) : twist η v = twist (pullFreq η) (forward v) := by
  simp only [twist, pullFreq, forward, Int.cast_add, Int.cast_sub]; congr 1; ring

@[simp] theorem pullFreq_zero : pullFreq 0 = 0 := by simp [pullFreq]

/-- An arbitrary translated window and ambient twist: the translation changes coefficients
only by a unit scalar. Applies wherever the *translated* argument is in the no-alias box. -/
theorem twisted_mask_fourier {B K : ℕ} (hK : 2*B ≤ K) (R S : ℕ) (ξ : ℝ × ℝ) (u z : Point)
    (hz : z + u ∈ square B) : twist ξ z * mask R S (z+u) =
      ∑ j : Grid K, (windowCoeff R S K j * twist (gridSlope j) u) * twist (ξ + gridSlope j) z := by
  rw [mask_fourier hK R S hz, mul_sum]
  refine sum_congr rfl (fun j _ ↦ ?_)
  rw [twist_add, twist_add_freq]; ring

/-- Unnormalized law in raw sums, allowing an arbitrary twist on the original `(t,h)`. -/
theorem sum_eq_twists {R S B K : ℕ} (hB : R+S ≤ B) (hK : 2*B ≤ K) (η : ℝ × ℝ) (F : Point → ℂ) :
    (∑ t ∈ box R, ∑ h ∈ box S, twist η (t,h) * F (t+h,t-h)) = ∑ j : Grid K, windowCoeff R S K j *
        ∑ z ∈ square B, twist (pullFreq η + gridSlope j) z * F z := by
  simp_rw [twist_original η]
  exact sum_twists_of_expansion hB _ _ (fun _ hz ↦ mask_fourier hK R S hz) (pullFreq η) F

/-- Ratio of the desired f118 counting-measure scale to the true number of long samples. -/
def relativeScale (L : ℝ) (R S : ℕ) : ℝ := L^2 / (volume R S : ℝ)

theorem relativeScale_nonneg (L : ℝ) (R S : ℕ) : 0 ≤ relativeScale L R S := by
  unfold relativeScale; positivity

/-- Independent lower bounds on the two inclusive widths give the normalization cap. -/
theorem relativeScale_le {L A D : ℝ} {R S : ℕ} (hL : 0 ≤ L)
    (hR : L ≤ A * (2*(R:ℝ)+1)) (hS : L ≤ D * (2*(S:ℝ)+1)) : relativeScale L R S ≤ A*D := by
  rw [relativeScale, div_le_iff₀ (by exact_mod_cast volume_pos R S)]
  calc
    L^2 = L*L := sq L
    _ ≤ (A * (2*(R:ℝ)+1)) * (D * (2*(S:ℝ)+1)) := mul_le_mul hR hS hL (hL.trans hR)
    _ = _ := by unfold volume; push_cast; ring

/-- In particular, the moving floor/ceiling widths in f159 cost no extra constant
as soon as the real first radius is at least `L/2` and the second is `⌈L⌉`. -/
theorem relativeScale_floor_ceil_le_one {L r : ℝ} (hL : 0 ≤ L) (hr : L/2 ≤ r) :
    relativeScale L ⌊r⌋₊ ⌈L⌉₊ ≤ 1 := by
  calc
    _ ≤ 2 * (1/2 : ℝ) := relativeScale_le hL
      (by linarith [Nat.lt_floor_add_one r, Nat.cast_nonneg (α := ℝ) ⌊r⌋₊])
      (by linarith [Nat.le_ceil L])
    _ = _ := by norm_num

/-- The row-dependent coefficient when the inner flat sum is divided by `L²`. -/
def scaledCoeff (L : ℝ) (R S K : ℕ) (j : Grid K) : ℂ :=
  (relativeScale L R S : ℂ) * windowCoeff R S K j

theorem norm_scaledCoeff_le (L : ℝ) (R S K : ℕ) (j : Grid K) :
    ‖scaledCoeff L R S K j‖ ≤ relativeScale L R S * modeBound j := by
  rw [scaledCoeff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (relativeScale_nonneg ..)]
  exact mul_le_mul_of_nonneg_left (norm_windowCoeff_le ..) (relativeScale_nonneg ..)

theorem scaled_l1 (L : ℝ) (R S K : ℕ) :
    (∑ j : Grid K, ‖scaledCoeff L R S K j‖) ≤ relativeScale L R S * budget K := by
  refine (sum_le_sum fun j _ ↦ norm_scaledCoeff_le L R S K j).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_modeBound_le K) (relativeScale_nonneg ..)

/-- Genuine uniform average in `(t,h)`; there is no extra determinant factor. -/
def boxMean (R S : ℕ) (G : Point → ℂ) : ℂ :=
  (∑ t ∈ box R, ∑ h ∈ box S, G (t,h)) / (volume R S : ℂ)

/-- Flat, non-wrapping twisted sum with the `L⁻²` normalization. -/
def flatTwist (B : ℕ) (L : ℝ) (ξ : ℝ × ℝ) (F : Point → ℂ) : ℂ :=
  (∑ z ∈ square B, twist ξ z * F z) / (L : ℂ)^2

private theorem divide_law {R S K : ℕ} {L : ℝ} (hL : L ≠ 0) (f : Grid K → ℂ) :
    (∑ j, windowCoeff R S K j * f j) / (volume R S : ℂ) =
      ∑ j, scaledCoeff L R S K j * (f j / (L : ℂ)^2) := by
  rw [sum_div]
  apply sum_congr rfl; intro j _
  simp only [scaledCoeff, relativeScale, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  field_simp

/-- Normalized window expansion before CS, with a fixed mode domain for all short rows. -/
theorem mean_eq_twists {R S B K : ℕ} (hB : R+S ≤ B) (hK : 2*B ≤ K) {L : ℝ} (hL : L ≠ 0)
    (η : ℝ × ℝ) (F : Point → ℂ) :
    boxMean R S (fun v ↦ twist η v * F (forward v)) = ∑ j : Grid K,
      scaledCoeff L R S K j * flatTwist B L (pullFreq η + gridSlope j) F := by
  unfold boxMean flatTwist
  change (∑ t ∈ box R, ∑ h ∈ box S, twist η (t,h) * F (t+h,t-h)) / _ = _
  rw [sum_eq_twists hB hK]
  exact divide_law hL _

/-- Full-lattice form: only `F` needs to vanish off the square. No requirement that
`R+S ≤ B`; no periodicity or support assumption on any single character. -/
theorem compact_mean_eq_twists {R S B K : ℕ} (hK : 2*B ≤ K) {L : ℝ} (hL : L ≠ 0)
    (η : ℝ × ℝ) (F : Point → ℂ) (hF : ∀ z ∉ square B, F z = 0) :
    boxMean R S (fun v ↦ twist η v * F (forward v)) = ∑ j : Grid K, scaledCoeff L R S K j *
      ((∑' z : Point, twist (pullFreq η + gridSlope j) z * F z) / (L : ℂ)^2) := by
  rw [← divide_law hL]
  unfold boxMean
  congr 1
  simp_rw [twist_original η]
  change (∑ t ∈ box R, ∑ h ∈ box S, (fun z ↦ twist (pullFreq η) z * F z) (t+h,t-h)) = _
  rw [sum_mask_mul_of_support R S B (fun z ↦ twist (pullFreq η) z * F z)
      (fun z hz ↦ by rw [hF z hz, mul_zero]),
    sum_twist_mask (square B) _ _ (fun _ hz ↦ mask_fourier hK R S hz) (pullFreq η) F]
  exact sum_congr rfl fun j _ ↦ congrArg (windowCoeff R S K j * ·) (tsum_eq_sum (s := square B)
    (f := fun z ↦ twist (pullFreq η + gridSlope j) z * F z) (fun z hz ↦ by rw [hF z hz, mul_zero])).symm

/-- Signed row weights and both long radii may be chosen per row. The sum over the
*same finite set of shifts* comes first on the right; coefficients stay inside the row sum. -/
theorem weighted_rows_eq_twists {ι : Type*} (U : Finset ι) (w : ι → ℂ) (R S : ι → ℕ)
    {B K : ℕ} (hB : ∀ i ∈ U, R i + S i ≤ B) (hK : 2*B ≤ K) {L : ℝ} (hL : L ≠ 0)
    (η : ι → ℝ × ℝ) (F : ι → Point → ℂ) :
    (∑ i ∈ U, w i * boxMean (R i) (S i) (fun v ↦ twist (η i) v * F i (forward v))) =
      ∑ j : Grid K, ∑ i ∈ U, (w i * scaledCoeff L (R i) (S i) K j) *
        flatTwist B L (pullFreq (η i) + gridSlope j) (F i) := by
  rw [sum_comm (s := univ) (t := U)]
  apply sum_congr rfl; intro i hi
  rw [mean_eq_twists (hB i hi) hK hL, mul_sum]
  exact sum_congr rfl (fun j _ ↦ (mul_assoc ..).symm)

/-- A uniform estimate on the flat tests transfers with the normalized Fourier budget. -/
theorem norm_mean_le {R S B K : ℕ} (hB : R+S ≤ B) (hK : 2*B ≤ K) {L : ℝ} (hL : L ≠ 0)
    (η : ℝ × ℝ) (F : Point → ℂ) {U : ℝ} (hU : 0 ≤ U)
    (hf : ∀ j : Grid K, ‖flatTwist B L (pullFreq η + gridSlope j) F‖ ≤ U) :
    ‖boxMean R S (fun v ↦ twist η v * F (forward v))‖ ≤ relativeScale L R S * budget K * U := by
  rw [mean_eq_twists hB hK hL]; refine (norm_sum_le ..).trans ?_
  simp only [norm_mul]
  refine (sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hf j) (norm_nonneg _)).trans ?_
  rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (scaled_l1 ..) hU

end Erdos773.OddPrimeWindow
