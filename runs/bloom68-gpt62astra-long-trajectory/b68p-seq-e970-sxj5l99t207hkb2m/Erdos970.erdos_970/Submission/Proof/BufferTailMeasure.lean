import Submission.Proof.BufferTailBand

/-! # Uniform upper measure on the near band

After extracting `log p / p`, the nominal kernel is stationary at
`log p = L/2`. Its deviation from eight is quadratic in the width. We
charge the two prefix discrepancies only once, on the *whole* band.
-/
namespace Erdos970.Research.Brun.Edge.Buffer.Tail
open Finset Real
noncomputable section

/-- In the log-prime measure the two normalized row costs have these kernels.
The nominal estimate keeps the cancellation of the two linear deviations. -/
theorem band_kernels {L H x : ℝ} (hL : 64 ≤ L) (hsq : H ^ 2 ≤ L)
    (hlo : L / 2 - H ≤ x) (hhi : x ≤ L / 2) :
    2 * L ^ 2 / (x * (L - x)) ≤ 8 + 64 * H ^ 2 / L ^ 2 ∧
    256 * L ^ 2 / (x * (L - x) ^ 2) ≤ 4096 / L := by
  have hL₀ : 0 < L := by linarith only [hL]
  have hx : L / 4 ≤ x := by linarith only [eight_width_le hL hsq, hlo, hL]
  have hy : L / 2 ≤ L - x := by linarith only [hhi]
  have hx₀ : 0 < x := (by positivity : 0 < L / 4).trans_le hx
  have hy₀ : 0 < L - x := (half_pos hL₀).trans_le hy
  have hprod := mul_le_mul hx hy (half_pos hL₀).le hx₀.le
  have hdiff := pow_le_pow_left₀ (sub_nonneg.mpr hhi) (by linarith only [hlo] : L / 2 - x ≤ H) 2
  constructor
  · rw [div_le_iff₀ (mul_pos hx₀ hy₀), add_mul]
    have hc : 8 * H ^ 2 ≤ 64 * H ^ 2 / L ^ 2 * (x * (L - x)) := calc
      _ = 64 * H ^ 2 / L ^ 2 * (L / 4 * (L / 2)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)
    nlinarith only [hc, hdiff]
  · rw [div_le_iff₀ (mul_pos hx₀ (sq_pos_of_pos hy₀))]
    calc
      _ = 4096 / L * (L / 4 * (L / 2) ^ 2) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul hx (pow_le_pow_left₀ (half_pos hL₀).le hy 2) (sq_nonneg _) hx₀.le) (by positivity)

/-- The absolute additive errors, in root secondary units. -/
def nominalError : ℝ := 8 * (2 * primeLogBound) + 64 * (1 + 2 * primeLogBound)

def boundaryError : ℝ := 4096 * (1 + 2 * primeLogBound)

def nearError : ℝ := nominalError + boundaryError

theorem nearError_pos : 0 < nearError := by
  have := primeLogBound_pos
  unfold nearError nominalError boundaryError
  positivity

/-- Separate finite budgets for the `2G` and `256F` terms of the sharp cap.
The errors are absolute: neither the starting buffer `H` nor the ending
buffer `D` occurs in them. Endpoints need not be integers. -/
theorem near_measure_nonneg {T H D : ℝ} (hT : 0 < T) (hL : 64 ≤ log T)
    (hD : 0 ≤ D) (hDH : D ≤ H) (hsq : H ^ 2 ≤ log T) :
    (∑ p ∈ band (log T) H D, 2 * primaryUnit (T / p)) ≤
        (8 * (H - D) + nominalError) * secondaryUnit T ∧
    (∑ p ∈ band (log T) H D, 256 * secondaryUnit (T / p)) ≤ boundaryError * secondaryUnit T := by
  let L := log T
  let S := band L H D
  let E := 2 * primeLogBound
  have hE : 0 ≤ E := mul_nonneg (by norm_num) primeLogBound_pos.le
  have hL₀ : 0 < L := by dsimp only [L]; linarith only [hL]
  have h8 : 8 * H ≤ L := eight_width_le hL hsq
  have hF : 0 ≤ secondaryUnit T := div_nonneg hT.le (sq_nonneg _)
  have hmass : (∑ p ∈ S, log p / (p : ℝ)) ≤ H - D + E := by
    have e := (abs_le.mp (band_mass (by linarith only [h8, hL₀] : H ≤ L / 2) hDH)).2
    dsimp only [S,E]; linarith only [e]
  have herr : (H - D + E) / L ≤ 1 + E := by
    apply (div_le_iff₀ hL₀).mpr
    have heL := mul_le_mul_of_nonneg_left (show 1 ≤ L by dsimp only [L]; linarith only [hL]) hE
    linarith only [heL, h8, hL₀, hD]
  have hrows (p : ℕ) (hp : p ∈ S) :
      2 * primaryUnit (T / p) ≤ (8 + 64 / L) * (log p / p) * secondaryUnit T ∧
      256 * secondaryUnit (T / p) ≤ (4096 / L) * (log p / p) * secondaryUnit T := by
    obtain ⟨hp', hlo, hhi⟩ := mem_band.mp hp
    have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp'.pos
    have hl₀ := log_pos (Nat.one_lt_cast.mpr hp'.one_lt : 1 < (p : ℝ))
    have hlo' := (lt_log_iff_exp_lt hp₀).mpr hlo
    have hhi' := (log_le_iff_le_exp hp₀).mpr hhi
    have hhi'' : log p ≤ L / 2 := by change log p ≤ L / 2 - D at hhi'; linarith only [hhi',hD]
    have hy₀ : 0 < L - log p := by linarith only [hhi'', hL₀]
    obtain ⟨hn, hb⟩ := band_kernels (L := L) hL hsq hlo'.le hhi''
    change 2 * L ^ 2 / _ ≤ 8 + 64 * H ^ 2 / L ^ 2 at hn
    have hsmall : 64 * H ^ 2 / L ^ 2 ≤ 64 / L := calc
      _ ≤ 64 * L / L ^ 2 := div_le_div_of_nonneg_right (by linarith only [hsq] : 64 * H^2 ≤ 64 * L) (sq_nonneg _)
      _ = _ := by field_simp
    have mulw {u v : ℝ} (h : u ≤ v) : u * (log p / p) * secondaryUnit T ≤ v * (log p / p) * secondaryUnit T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (div_nonneg hl₀.le hp₀.le)) hF
    constructor
    · apply le_trans (le_of_eq ?_) (mulw (hn.trans (add_le_add le_rfl hsmall)))
      unfold primaryUnit secondaryUnit
      rw [log_div hT.ne' hp₀.ne']; change 2 * (T / p / (L - log p)) = _ * _ * (T / L ^ 2)
      field_simp [hL₀.ne', hl₀.ne', hy₀.ne', hp₀.ne']
    · apply le_trans (le_of_eq ?_) (mulw hb)
      unfold secondaryUnit
      rw [log_div hT.ne' hp₀.ne']; change 256 * (T / p / (L - log p) ^ 2) = _ * _ * (T / L ^ 2)
      field_simp [hL₀.ne', hl₀.ne', hy₀.ne', hp₀.ne']
  have total (f : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
      (hf : ∀ p ∈ S, f p ≤ c * (log p / p) * secondaryUnit T) :
      ∑ p ∈ S, f p ≤ c * (H - D + E) * secondaryUnit T := calc
    _ ≤ ∑ p ∈ S, c * (log p / p) * secondaryUnit T := sum_le_sum hf
    _ = c * (∑ p ∈ S, log p / p) * secondaryUnit T := by rw [← sum_mul, ← mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass hc) hF
  constructor
  · apply (total _ _ (by positivity) (fun p hp => (hrows p hp).1)).trans
    apply mul_le_mul_of_nonneg_right _ hF
    calc
      _ = 8 * (H - D) + 8 * E + 64 * ((H - D + E) / L) := by ring
      _ ≤ _ := by change _ ≤ 8 * (H - D) + (8 * E + 64 * (1 + E)); linarith only [herr]
  · apply (total _ _ (by positivity) (fun p hp => (hrows p hp).2)).trans
    apply mul_le_mul_of_nonneg_right _ hF
    calc
      _ = 4096 * ((H - D + E) / L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left herr (by norm_num)

/-- The original positive-buffer interface for the covered-tail estimates. -/
theorem near_measure {T H D : ℝ} (hT : 0 < T) (hL : 64 ≤ log T)
    (hD : 1 ≤ D) (hDH : D ≤ H) (hsq : H ^ 2 ≤ log T) :
    (∑ p ∈ band (log T) H D, 2 * primaryUnit (T / p)) ≤
        (8 * (H - D) + nominalError) * secondaryUnit T ∧
    (∑ p ∈ band (log T) H D, 256 * secondaryUnit (T / p)) ≤ boundaryError * secondaryUnit T :=
  near_measure_nonneg hT hL (zero_le_one.trans hD) hDH hsq

end
end Erdos970.Research.Brun.Edge.Buffer.Tail
