import Submission.E138.EllipticCalculus
import Submission.E138.EllipticEstimate

/-! Two smooth periodic sine potentials with a frozen elliptic gauge. The radius
is allowed to depend on the dimension, so it suffices to estimate the variation
of the gauge in the ordinary sup norm. -/
namespace E138
noncomputable section
namespace Elliptic
open scoped BigOperators
variable {m : ℕ}

private theorem sum_bound {f : Fin m → ℝ} {K : ℝ} (hK : 0 ≤ K) (hf : ∀ i, |f i| ≤ K) :
    |∑ i, f i| ≤ ((m : ℝ) + 1) * K := calc
  _ ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
  _ ≤ ∑ _ : Fin m, K := Finset.sum_le_sum fun i _ => hf i
  _ = (m : ℝ) * K := by simp [nsmul_eq_mul]
  _ ≤ _ := by linarith

private theorem scale_bound {p : ℝ} (z : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : |p * z| ≤ |z| := by
  rw [abs_mul, abs_of_nonneg hp]
  exact mul_le_of_le_one_left (abs_nonneg z) hp'

private theorem coord_bound (v : Vect m) (i : Fin m) : |v i| ≤ ‖v‖ := norm_le_pi_norm v i

theorem gauge_bound (x : Vect m) : |H x| ≤ 2 * ((m : ℝ) + 1) := by
  rw [H, abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [mul_one] using sum_bound zero_le_one (fun i =>
    (scale_bound (S x i) (b_pos i).le (b_le_one i)).trans (Real.abs_sin_le_one _))

private theorem lin_bound (x w : Vect m) : |lin (S x) w| ≤ ((m : ℝ) + 1) * ‖w‖^2 := by
  apply sum_bound (sq_nonneg _); intro i
  have hw : w i^2 ≤ ‖w‖^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (coord_bound w i) 2
  calc
    _ ≤ |S x i * w i^2| := scale_bound _ (a_pos i).le (a_le_one i)
    _ = |S x i| * w i^2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg (w i))]
    _ ≤ 1 * ‖w‖^2 := mul_le_mul (Real.abs_sin_le_one _) hw (sq_nonneg _) zero_le_one
    _ = _ := one_mul _

private def lips (m : ℕ) := 2 * ((m : ℝ) + 1) * freq
private theorem lips_pos (m : ℕ) : 0 < lips m := by
  unfold lips; exact mul_pos (by positivity) freq_pos

private theorem gauge_move (x v : Vect m) (u : ℝ) :
    |H (x + u • v) - H x| ≤ lips m * (|u| * ‖v‖) := by
  have hs (i : Fin m) : |S (x + u • v) i - S x i| ≤ freq * (|u| * ‖v‖) := calc
    _ ≤ |freq * (x + u • v) i - freq * x i| := Real.abs_sin_sub_sin_le _ _
    _ = |freq * (u * v i)| := by
      congr 1; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    _ = freq * (|u| * |v i|) := by simp only [abs_mul, abs_of_pos freq_pos]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (coord_bound v i) (abs_nonneg _)) freq_pos.le
  have eqn : H (x + u • v) - H x = 2 * ∑ i, b i * (S (x + u • v) i - S x i) := by
    simp only [H, mul_sub, Finset.sum_sub_distrib]
  rw [eqn, abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
  calc
    _ ≤ 2 * (((m : ℝ) + 1) * (freq * (|u| * ‖v‖))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_bound (mul_nonneg freq_pos.le (by positivity)) fun i =>
        (scale_bound _ (b_pos i).le (b_le_one i)).trans (hs i)
    _ = _ := by unfold lips; ring

def chordRadius (m : ℕ) : ℝ := floorWeight m / (4 * (lips m * ((m : ℝ) + 1)))
def chordBend (m : ℕ) : ℝ := floorWeight m / 4 * freq^2

theorem chordRadius_pos (m : ℕ) : 0 < chordRadius m :=
  div_pos (floorWeight_pos m) (mul_pos (by norm_num) (mul_pos (lips_pos m) (by positivity)))
theorem chordBend_pos (m : ℕ) : 0 < chordBend m :=
  mul_pos (div_pos (floorWeight_pos m) (by norm_num)) (pow_pos freq_pos _)

theorem chord_curved (x v : Vect m) (u : ℝ) (hu : |u| * ‖v‖ ≤ chordRadius m) :
    chordBend m * ‖v‖^2 ≤ deriv (deriv (fun t : ℝ => G (x + t • v) - H x * F (x + t • v))) u := by
  let y := x + u • v
  let w := freq • v
  have cost : (lips m * (|u| * ‖v‖)) * ((m : ℝ) + 1) ≤ floorWeight m / 4 := by
    have hh := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4)
      (mul_pos (lips_pos m) (by positivity : 0 < (m : ℝ) + 1)))).mp hu
    linarith only [hh]
  have herr : |(H y - H x) * lin (S y) w| ≤ floorWeight m / 4 * ‖w‖^2 := by
    rw [abs_mul]
    calc
      _ ≤ (lips m * (|u| * ‖v‖)) * (((m : ℝ) + 1) * ‖w‖^2) :=
        mul_le_mul (gauge_move x v u) (lin_bound y w) (abs_nonneg _) (mul_nonneg (lips_pos m).le (by positivity))
      _ = ((lips m * (|u| * ‖v‖)) * ((m : ℝ) + 1)) * ‖w‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right cost (sq_nonneg _)
  have hdiff : curve (S y) (C y) w (H y) - curve (S y) (C y) w (H x) = (H y - H x) * lin (S y) w := by
    unfold curve; ring
  rw [deriv2_line]
  calc
    chordBend m * ‖v‖^2 = floorWeight m / 4 * ‖w‖^2 := by
      rw [chordBend, show ‖w‖ = freq * ‖v‖ by simp [w, norm_smul, Real.norm_eq_abs, abs_of_pos freq_pos], mul_pow]
      ring
    _ ≤ curve (S y) (C y) w (H x) := by
      linarith only [curve_center y w, norm_energy w, (abs_le.mp herr).2, hdiff]

end Elliptic

/-- Two periodic trigonometric polynomials with a positive, dimension-dependent
lower bound for the frozen scalar second derivative on all sufficiently short chords. -/
noncomputable def ellipticPair (m : ℕ) : FinePair m where
  F := Elliptic.F
  G := Elliptic.G
  H := Elliptic.H
  smoothF := Elliptic.smoothF
  smoothG := Elliptic.smoothG
  perF := Elliptic.perF
  perG := Elliptic.perG
  bound := 2 * ((m : ℝ) + 1)
  radius := Elliptic.chordRadius m
  bend := Elliptic.chordBend m
  bound_nonneg := by positivity
  bounded := Elliptic.gauge_bound
  radius_pos := Elliptic.chordRadius_pos m
  bend_pos := Elliptic.chordBend_pos m
  curved := Elliptic.chord_curved

end
end E138
