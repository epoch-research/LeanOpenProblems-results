import Submission.PhaseSeedPolar
import Submission.PhaseSeedCoordinates

/-! Uniform bearing and radius estimates at positive aperture. In each bank
`t` is the base radius *with* its signed quadratic correction. -/

noncomputable section
namespace Erdos97.Counter.SeedData

structure CartesianEstimate (x y s t : ℝ) : Prop where
  x_gt : 6 / 25 < x
  angle : |bearing x y - s| ≤ 26 * M ^ 3
  norm : |radius x y - t| ≤ 100 * M ^ 4

lemma rich_estimate {v : ℝ} (hv₀ : 0 ≤ v) (hv : v ≤ M) :
    CartesianEstimate (richX v) (richY v) v (3 / 4 - 3 / 32 * v ^ 2) := by
  let x := richX v
  let y := richY v
  let t : ℝ := 3 / 4 - 3 / 32 * v ^ 2
  have hX : x = 3 / 4 - 15 / 32 * v ^ 2 := rfl
  have hT : t = 3 / 4 - 3 / 32 * v ^ 2 := rfl
  have hv₂ := pow_le_pow_left₀ hv₀ hv 2
  have hx : 6 / 25 < x := by linarith only [hX, hv₂, M_sq_small]
  refine ⟨hx, ?_, ?_⟩
  · have hd : |3 / 4 - x| ≤ 2 * M ^ 2 := by
      rw [hX, abs_le]; constructor <;> linarith only [hv₂, sq_nonneg v, sq_nonneg M]
    rw [show richY v = v * (3 / 4) by unfold richY; ring]
    exact bearing_close M_pos.le M_sq_small hx hv₀ (by linarith only [hv, M_pos]) (by norm_num) hd
  · change |radius x y - t| ≤ 100 * M ^ 4
    have hsq : radius x y ^ 2 - t ^ 2 = 27 / 128 * v ^ 4 := by
      rw [radius_sq, hX, hT]; dsimp [y, richY]; ring
    have hsum : 1 ≤ radius x y + t := by
      linarith only [x_le_radius x y, hX, hT, hv₂, M_sq_small]
    have h := times_abs_sub_le (by norm_num : (0 : ℝ) ≤ 1) hsum
    rw [hsq, abs_of_nonneg (by positivity : 0 ≤ 27 / 128 * v ^ 4), one_mul] at h
    linarith only [h, pow_le_pow_left₀ hv₀ hv 4, pow_nonneg M_pos.le 4]

lemma weak_estimate {v w : ℝ} (hv₀ : 0 ≤ v) (hv : v ≤ M) (hw₀ : 0 ≤ w) (hw : w ≤ M) :
    CartesianEstimate (weakX v w) (weakY v w) (v + w) (1 / 4 + 3 / 32 * (v ^ 2 + w ^ 2)) := by
  let s := v + w
  let P := v ^ 2 + w ^ 2
  let A := bendA v w
  let B := bendB v w
  let H := sag A B
  let x := weakX v w
  let k : ℝ := 1 / 4 - 5 / 8 * H
  have hX : x = 1 / 4 + 15 / 64 * P - H := by dsimp [x, weakX, P, H, A, B]; ring
  have hK : k = 1 / 4 - 5 / 8 * H := rfl
  have hs₀ : 0 ≤ s := add_nonneg hv₀ hw₀
  have hs : s ≤ 2 * M := by dsimp [s]; linarith only [hv, hw]
  have hs₂ : s ^ 2 ≤ 4 * M ^ 2 := by linarith only [pow_le_pow_left₀ hs₀ hs 2]
  have hP₀ : 0 ≤ P := add_nonneg (sq_nonneg v) (sq_nonneg w)
  have hP : P ≤ 2 * M ^ 2 := by
    dsimp [P]; linarith only [pow_le_pow_left₀ hv₀ hv 2, pow_le_pow_left₀ hw₀ hw 2]
  have hBend := bend_for_pair hv₀ hv hw₀ hw
  have hH₀ : 0 ≤ H := hBend.nonneg
  have hH : H ≤ 5 * M ^ 2 := hBend.le_quad
  have hx : 6 / 25 < x := by linarith only [hX, hP₀, hH, M_sq_small]
  refine ⟨hx, ?_, ?_⟩
  · have hk₀ : 0 ≤ k := by linarith only [hK, hH, M_sq_small]
    have hd : |k - x| ≤ 2 * M ^ 2 := by
      rw [hK, hX, abs_le]; constructor <;> linarith only [hP₀, hP, hH₀, hH, sq_nonneg M]
    exact bearing_close M_pos.le M_sq_small hx hs₀ hs hk₀ hd
  · -- First compare the norm with x + a*s²/2 by taking a difference of squares.
    let T := x + s ^ 2 / 8
    have hH₁ : H ≤ 1 := by linarith only [hH, M_sq_small]
    have hinner : |k ^ 2 - x / 4 - s ^ 2 / 64| ≤ 2 * M ^ 2 := by
      have he : k ^ 2 - x / 4 - s ^ 2 / 64 =
          25 / 64 * H ^ 2 - H / 16 - 15 / 256 * P - s ^ 2 / 64 := by rw [hX, hK]; ring
      rw [he, abs_le]
      constructor <;> linarith only [hH₀, hH, hP₀, hP, hs₂, sq_nonneg s, sq_nonneg M,
        sq_nonneg H, mul_le_mul_of_nonneg_right hH₁ hH₀]
    have he : radius x (s * k) ^ 2 - T ^ 2 = s ^ 2 * (k ^ 2 - x / 4 - s ^ 2 / 64) := by
      rw [radius_sq]; dsimp [T]; ring
    have hsq : |radius x (s * k) ^ 2 - T ^ 2| ≤ 8 * M ^ 4 := by
      rw [he, abs_mul, abs_of_nonneg (sq_nonneg s)]
      calc
        _ ≤ (4 * M ^ 2) * (2 * M ^ 2) := mul_le_mul hs₂ hinner (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hsum : 1 / 3 ≤ radius x (s * k) + T := by
      dsimp [T]; linarith only [x_le_radius x (s * k), hx, sq_nonneg s]
    have hrt : |radius x (s * k) - T| ≤ 24 * M ^ 4 := by
      linarith only [times_abs_sub_le (by norm_num : (0 : ℝ) ≤ 1 / 3) hsum, hsq]
    -- The quadratic correction that survives the fold is exactly +(3/32)*P.
    have hT : T - (1 / 4 + 3 / 32 * P) = -(H - (A + B) / 2) := by
      dsimp only [T]; rw [hX]; dsimp only [s, P, A, B, bendA, bendB]; ring
    have htc : |T - (1 / 4 + 3 / 32 * P)| ≤ 21 * M ^ 4 := by
      rw [hT, abs_neg]; exact hBend.approx
    calc
      |radius x (s * k) - (1 / 4 + 3 / 32 * P)| ≤
          |radius x (s * k) - T| + |T - (1 / 4 + 3 / 32 * P)| := abs_sub_le _ T _
      _ ≤ 100 * M ^ 4 := by linarith only [hrt, htc, pow_nonneg M_pos.le 4]

end Erdos97.Counter.SeedData
