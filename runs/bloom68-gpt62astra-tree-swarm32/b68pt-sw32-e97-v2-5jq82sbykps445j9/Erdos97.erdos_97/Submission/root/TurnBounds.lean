import FormalConjecturesUtil

/-! # Integer-coordinate enclosures certify local orientation. -/

namespace E97Cert

/-- The error in one edge is at most the sum of its endpoint errors. -/
theorem sub_error {u v a b D E : ℝ} (hu : |D*u-a| ≤ E) (hv : |D*v-b| ≤ E) :
    |D*(v-u)-(b-a)| ≤ 2*E := by
  calc
    _ = |(D*v-b) + -(D*u-a)| := by ring_nf
    _ ≤ |D*v-b| + |-(D*u-a)| := abs_add_le ..
    _ ≤ 2*E := by rw [abs_neg]; linarith

private theorem product_error {x y a b E : ℝ} (hx : |x-a| ≤ E) (hy : |y-b| ≤ E) :
    |x*y-a*b| ≤ E * |a|+ E * |b| + E^2 := by
  have hE : 0 ≤ E := le_trans (abs_nonneg _) hx
  calc
    _ = |a*(y-b)+(x-a)*b+(x-a)*(y-b)| := by ring_nf
    _ ≤ |a| * |y-b|+|x-a| * |b|+|x-a| * |y-b| := by
      rw [← abs_mul, ← abs_mul, ← abs_mul]
      exact (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
    _ ≤ |a| * E+E * |b|+E*E := by
      gcongr
    _ = _ := by ring

/-- Rational integer centres for two successive edges. All coordinates of
both vectors are at error `E`, in units of the positive common scale `D`.
The sole explicit determinant-margin check is over integers. -/
theorem turn_of_margin {x y X Y D : ℝ} (hD : 0 < D) (u v U V E : ℤ)
    (hx : |D*x-u| ≤ E) (hy : |D*y-v| ≤ E) (hX : |D*X-U| ≤ E) (hY : |D*Y-V| ≤ E)
    (h : E*(|u|+|v|+|U|+|V|) + 2*E^2 < u*V-v*U) : x*Y > y*X := by
  have hm : (E:ℝ)*(|(u:ℝ)|+|(v:ℝ)|+|(U:ℝ)|+|(V:ℝ)|)+2*(E:ℝ)^2 < (u:ℝ)*V-v*U := by exact_mod_cast h
  have h1 := (abs_le.mp (product_error hx hY)).1
  have h2 := (abs_le.mp (product_error hy hX)).2
  have t : 0 < (D*D)*(x*Y-y*X) := by nlinarith only [h1,h2,hm]
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (mul_pos hD hD)).mp t)

/-- Sign tests on a single scaled real edge. -/
theorem increase_of_margin {u v D : ℝ} (hD : 0 < D) (a b E : ℤ)
    (hu : |D*u-a| ≤ E) (hv : |D*v-b| ≤ E) (h : 2*E < b-a) : u < v := by
  have hh : 2*(E:ℝ) < (b:ℝ)-a := by exact_mod_cast h
  have p := (abs_le.mp (sub_error hu hv)).1
  apply (mul_lt_mul_iff_right₀ hD).mp
  linarith

def turnMargin (A B : ℕ → ℤ) (E : ℤ) (j : ℕ) : Prop :=
  let u := A (j+1)-A j
  let v := B (j+1)-B j
  let U := A (j+2)-A (j+1)
  let V := B (j+2)-B (j+1)
  2*E*(|u|+|v|+|U|+|V|) + 2*(2*E)^2 < u*V-v*U

/-- Certify an orientation of word length three from point data. -/
theorem triple_of_margin {w : ℕ → ℂ} {D : ℝ} (hD : 0 < D) (A B : ℕ → ℤ) (E : ℤ) (j : ℕ)
    (hx : ∀ k, j ≤ k → k ≤ j+2 → |D * (w k).re-A k| ≤ E)
    (hy : ∀ k, j ≤ k → k ≤ j+2 → |D * (w k).im-B k| ≤ E) (h : turnMargin A B E j) :
      ((w (j+1)).re-(w j).re)*((w (j+2)).im-(w (j+1)).im) >
      ((w (j+1)).im-(w j).im)*((w (j+2)).re-(w (j+1)).re) := by
  apply turn_of_margin hD (A (j+1)-A j) (B (j+1)-B j) (A (j+2)-A (j+1)) (B (j+2)-B (j+1)) (2*E)
  · simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat] using
      sub_error (hx j (by omega) (by omega)) (hx (j+1) (by omega) (by omega))
  · simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat] using
      sub_error (hy j (by omega) (by omega)) (hy (j+1) (by omega) (by omega))
  · simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat] using
      sub_error (hx (j+1) (by omega) (by omega)) (hx (j+2) (by omega) (by omega))
  · simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat] using
      sub_error (hy (j+1) (by omega) (by omega)) (hy (j+2) (by omega) (by omega))
  · exact h

end E97Cert
