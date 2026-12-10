import Submission.Proof.ClassSmooth126Kernel

/-! # A uniform owner grid, without differentiating Fourier weights

On a factor-two owner dyad the numerical weight is Lipschitz with respect to
relative change of `1/(p*m*q*n)`. Use differences of geometric-series
numerators/denominators (not the trivial derivative of a sum of length `N`).
One short sinc absorbs the length of the long box. Thus the cost is uniform
also for small conductors, independent of the number of sites per class.
-/
namespace Erdos970.Research.ClassSmooth126
open Finset
noncomputable section

private theorem pow_diff (z w : ℂ) (k : ℕ) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖z^k-w^k‖ ≤ k*‖z-w‖ := by
  rw [← geom_sum₂_mul, norm_mul]; apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc _ ≤ ∑ i ∈ range k, ‖z ^ i * w ^ (k-1-i)‖ := norm_sum_le ..
       _ ≤ ∑ _i ∈ range k, (1:ℝ) := sum_le_sum fun i _ => by
             simp only [norm_mul, norm_pow]; exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hz)
               (by positivity) (pow_le_one₀ (norm_nonneg _) hw)
       _ = _ := by simp

private theorem rel_wave (h : ℤ) {u v : ℝ} {ε : ℝ} (hd : |u-v| ≤ ε*u) :
    ‖wave (h*u)-wave (h*v)‖ ≤ 8 * ε * (|(h:ℝ)| *u) := by
  apply (wave_sub_le ..).trans; rw [← mul_sub, abs_mul]
  calc _ ≤ 8*(|(h:ℝ)| *(ε*u)) := mul_le_mul (by linarith [Real.pi_lt_four])
             (mul_le_mul_of_nonneg_left hd (abs_nonneg _)) (by positivity) (by norm_num)
       _ = _ := by ring

private theorem geom_cross (A : ℕ) (x y : ℝ) :
    (geom A x - geom A y) * (wave x-1) =
    (wave x ^ A - wave y ^ A) + geom A y * (wave y - wave x) := by
  have e (t : ℝ) : geom A t * (wave t-1) = wave t^A - 1 := geom_sum_mul ..
  linear_combination e x - e y

/-- Finite-difference analogue of the logarithmic derivative bound. A single
extra smoothing box absorbs the term proportional to `width`. -/
theorem numerical_relative (N b k : ℕ) {h : ℤ} (hn : h ≠ 0) {u v ε : ℝ}
    (hu : 0 < u) (hv : 0 < v) (huv : v ≤ 2*u) (hd : |u-v| ≤ ε*u)
    (hx : 2*|(h:ℝ)*u| ≤ 1) (hy : 2*|(h:ℝ)*v| ≤ 1) :
    ‖numerical N b (k+1) h u - numerical N b (k+1) h v‖ ≤
      ε * (16*((width N b (k+1):ℝ)/((b:ℝ)+1)) + 8*(k+1) + 9) := by
  let A := width N b (k+1)
  let d := |(h:ℝ)|
  let x := (h:ℝ)*u
  let y := (h:ℝ)*v
  let X := box b x
  let Y := box b y
  let U := geom A (-x)
  let V := geom A (-y)
  let B := (b:ℝ)+1
  have hd1 : 1 ≤ d := by
    have hh : 1 ≤ h.natAbs := Int.natAbs_pos.mpr hn
    simpa only [d, Nat.cast_natAbs, Int.cast_abs] using (Nat.one_le_cast.mpr hh : (1:ℝ) ≤ h.natAbs)
  have dp : 0 < d := by linarith
  have bp : 0 < B := by dsimp [B]; positivity
  have ep : 0 ≤ ε := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hd) hu
  have ax : |x| = d*u := by rw [abs_mul, abs_of_pos hu]
  have ay : |y| = d*v := by rw [abs_mul, abs_of_pos hv]
  have un : ‖U‖ ≤ 1/(d*u) := by
    apply (geom_sinc A (t := -x) (by rw [abs_neg,ax]; positivity) (by simpa only [abs_neg] using hx)).trans
    rw [abs_neg,ax]; apply one_div_le_one_div_of_le (mul_pos dp hu); linarith [mul_pos dp hu]
  have vn : ‖V‖ ≤ 1/(d*v) := by
    apply (geom_sinc A (t := -y) (by rw [abs_neg,ay]; positivity) (by simpa only [abs_neg] using hy)).trans
    rw [abs_neg,ay]; apply one_div_le_one_div_of_le (mul_pos dp hv); linarith [mul_pos dp hv]
  have vv : v * ‖V‖ * d ≤ 1 := by
    calc _ ≤ v*(1/(d*v))*d := by gcongr
         _ = 1 := by field_simp
  have uu : u * ‖U‖ ≤ 1 := by
    calc _ ≤ u*(1/(d*u)) := by gcongr
         _ = 1/d := by field_simp
         _ ≤ 1 := (div_le_one dp).mpr hd1
  have xn : ‖X‖ ≤ 1 := norm_box_le ..
  have yn : ‖Y‖ ≤ 1 := norm_box_le ..
  have xs : ‖X‖ ≤ 1/(d*u*B) := by
    apply (box_sinc b (t := x) (by rw [ax]; positivity) hx).trans
    rw [ax]; change 1/(2*(d*u)*B) ≤ 1/(d*u*B); apply one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right _ bp.le); linarith [mul_pos dp hu]
  have xp : ‖X^(k+1)‖ ≤ ‖X‖ := by rw [norm_pow,pow_succ]; exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) xn)
  -- A geometric numerator costs A; divide by the chord at x, not by a mesh-dependent quantity.
  have uvwave : ‖wave (-x)-wave (-y)‖ ≤ 8*ε*(d*u) := by
    simpa only [Int.cast_neg, neg_mul, abs_neg, x, y, d] using rel_wave (-h) hd
  have gdiff : ‖U-V‖ ≤ 8*ε*((A:ℝ)+‖V‖) := by
    have ch : d*u ≤ ‖wave (-x)-1‖ := by
      have := chord (-x) (by simpa only [abs_neg] using hx)
      rw [abs_neg,ax] at this; linarith [mul_pos dp hu]
    have hc : ‖U-V‖*(d*u) ≤ ((A:ℝ)+‖V‖) * (8*ε*(d*u)) := calc
      _ ≤ ‖(U-V)*(wave (-x)-1)‖ := by rw [norm_mul]; gcongr
      _ ≤ ‖wave (-x)^A-wave (-y)^A‖ + ‖V * (wave (-y)-wave (-x))‖ := by rw [show (U-V)*(wave (-x)-1) = _ from geom_cross A (-x) (-y)]; apply norm_add_le
      _ ≤ _ := by rw [norm_mul, norm_sub_rev (wave (-y))]; rw [add_mul]; exact add_le_add
                       ((pow_diff _ _ _ (norm_wave _).le (norm_wave _).le).trans (mul_le_mul_of_nonneg_left uvwave (by positivity))) (mul_le_mul_of_nonneg_left uvwave (norm_nonneg _))
    apply le_of_mul_le_mul_right _ (mul_pos dp hu)
    exact hc.trans_eq (by ring)
  have pdiff := pow_diff X Y (k+1) xn yn
  -- For the short-factor difference use the sinc of V if needed. Directly using
  -- the trivial short-box difference would leave a factor B*u from the long box;
  -- instead bound that difference uniformly by a second geometric cross identity.
  have short : ‖X-Y‖ ≤ 16*ε := by
    have ch : d*u ≤ ‖wave x-1‖ := by have := chord x hx; rw [ax] at this; linarith [mul_pos dp hu]
    have ec : (X-Y)*(wave x-1) = ((wave x^(b+1)-wave y^(b+1))/((b:ℂ)+1)) + Y*(wave y-wave x) := by
      dsimp [X,Y,box]; linear_combination geom_cross (b+1) x y / ((b:ℂ)+1)
    have hc : ‖X-Y‖*(d*u) ≤ (16*ε)*(d*u) := calc
      _ ≤ ‖(X-Y)*(wave x-1)‖ := by rw [norm_mul]; gcongr
      _ ≤ ‖(wave x^(b+1)-wave y^(b+1))/((b:ℂ)+1)‖+‖Y*(wave y-wave x)‖ := by rw [ec]; apply norm_add_le
      _ ≤ _ := by
        rw [norm_div,← Nat.cast_one (R := ℂ),← Nat.cast_add, Complex.norm_natCast, norm_mul,norm_sub_rev (wave y)]
        have ww := rel_wave h hd
        have a := (div_le_iff₀ (by positivity : (0:ℝ)<(b+1:ℕ))).2 (show ‖wave x^(b+1)-wave y^(b+1)‖ ≤ ‖wave x-wave y‖*(b+1:ℕ) by simpa [mul_comm] using pow_diff (wave x) (wave y) (b+1) (norm_wave _).le (norm_wave _).le)
        have c := mul_le_of_le_one_left (norm_nonneg (wave x-wave y)) yn
        change ‖wave x-wave y‖ ≤ 8*ε*(d*u) at ww; linarith
    exact le_of_mul_le_mul_right hc (mul_pos dp hu)
  have sm : v*‖V‖*‖X^(k+1)-Y^(k+1)‖ ≤ 8*ε*(k+1) := by
    -- Use the sharper `1/(2*d)` bound for v*V here.
    have vl : v*‖V‖ ≤ 1/2 := calc
      _ ≤ v*(1/(2*|(-y)|)) := mul_le_mul_of_nonneg_left (geom_sinc _ (by rw [abs_neg,ay]; positivity) (by simpa only [abs_neg] using hy)) hv.le
      _ = (1/2)/d := by rw [abs_neg,ay]; field_simp
      _ ≤ 1/2 := div_le_self (by norm_num) hd1
    calc _ ≤ (1/2) * ((k+1:ℕ)*(16*ε)) := mul_le_mul vl (pdiff.trans (mul_le_mul_of_nonneg_left short (by positivity))) (norm_nonneg _) (by norm_num)
         _ = _ := by push_cast; ring
  have vle : v*‖V‖ ≤ 1 := by nlinarith [mul_nonneg (mul_nonneg hv.le (norm_nonneg V)) (sub_nonneg.mpr hd1)]
  have vs : v * ‖X^(k+1)‖ ≤ 2/B := calc
    _ ≤ (2*u) * (1/(d*u*B)) := mul_le_mul huv (xp.trans xs) (norm_nonneg _) (by positivity)
    _ = (2/B)/d := by field_simp
    _ ≤ _ := div_le_self (by positivity) hd1
  have xone := xp.trans xn
  have md : v*‖U-V‖*‖X^(k+1)‖ ≤ 16*ε*((A:ℝ)/B) + 8*ε := calc
    _ ≤ v*(8*ε*((A:ℝ)+‖V‖))*‖X^(k+1)‖ := by gcongr
    _ = (8*ε*A) * (v*‖X^(k+1)‖) + (8*ε) * ((v*‖V‖)*‖X^(k+1)‖) := by ring
    _ ≤ (8*ε*A)*(2/B) + (8*ε)*1 := add_le_add (mul_le_mul_of_nonneg_left vs (by positivity)) (mul_le_mul_of_nonneg_left (mul_le_one₀ vle (norm_nonneg _) xone) (by positivity))
    _ = _ := by ring
  have norm1 : |u-v| *‖U‖*‖X^(k+1)‖ ≤ ε := calc
    _ ≤ (ε*u)*‖U‖*1 := mul_le_mul (mul_le_mul_of_nonneg_right hd (norm_nonneg _)) xone (norm_nonneg _) (by positivity)
    _ ≤ ε := by rw [mul_one,mul_assoc]; exact mul_le_of_le_one_right ep uu
  change ‖(u:ℂ)*U*X^(k+1)-(v:ℂ)*V*Y^(k+1)‖ ≤ _
  have eqn : (u:ℂ)*U*X^(k+1)-(v:ℂ)*V*Y^(k+1) = ((u:ℂ)-v)*U*X^(k+1) + (v:ℂ)*(U-V)*X^(k+1) + (v:ℂ)*V*(X^(k+1)-Y^(k+1)) := by ring
  rw [eqn]
  calc _ ≤ (_ + _) + _ := (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
       _ ≤ _ := by simp only [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv];
                   change _ ≤ ε * (16*((A:ℝ)/B) + 8*(k+1) + 9); linarith [norm1,md,sm]

end
end Erdos970.Research.ClassSmooth126
