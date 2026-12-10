import Submission.PhaseBase

/-! Polar coordinates on the folded, positive-x half plane. -/

noncomputable section
namespace Erdos97.Counter.SeedData

def radius (x y : ℝ) : ℝ := Real.sqrt (x ^ 2 + y ^ 2)

def bearing (x y : ℝ) : ℝ := Real.arctan (y / x)

lemma radius_sq (x y : ℝ) : radius x y ^ 2 = x ^ 2 + y ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma x_le_radius (x y : ℝ) : x ≤ radius x y :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg y))

lemma polar_components {x y : ℝ} (hx : 0 < x) :
    radius x y * Real.cos (bearing x y) = x ∧
    radius x y * Real.sin (bearing x y) = y := by
  have hs : x ^ 2 + y ^ 2 = x ^ 2 * (1 + (y / x) ^ 2) := by
    field_simp
  have ht : 0 < Real.sqrt (1 + (y / x) ^ 2) := by positivity
  rw [radius, hs, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le,
    bearing, Real.cos_arctan, Real.sin_arctan]
  constructor <;> field_simp

/-- The physical weak point is the negative of its folded Cartesian point. -/
lemma polar_bar {x y X Y : ℝ} (hx : 0 < x) (hX : 0 < X)
    (h : (x + X) ^ 2 + (y + Y) ^ 2 = 1) :
    radius X Y ^ 2 + radius x y ^ 2 + 2 * radius X Y * radius x y *
      Real.cos (bearing X Y - bearing x y) = 1 := by
  obtain ⟨hxc, hys⟩ := polar_components (y := y) hx
  obtain ⟨hXc, hYs⟩ := polar_components (y := Y) hX
  rw [Real.cos_sub]
  calc
    _ = radius X Y ^ 2 + radius x y ^ 2 +
        2 * ((radius X Y * Real.cos (bearing X Y)) * (radius x y * Real.cos (bearing x y)) +
        (radius X Y * Real.sin (bearing X Y)) * (radius x y * Real.sin (bearing x y))) := by ring
    _ = 1 := by rw [radius_sq, radius_sq, hXc, hxc, hYs, hys]; linarith only [h]

/-- Cubic error bound, obtained by differentiating the lower and upper envelopes. -/
lemma arctan_cubic {t : ℝ} (ht : 0 ≤ t) : |Real.arctan t - t| ≤ t ^ 3 / 3 := by
  have m₁ : Monotone (fun x : ℝ => x - Real.arctan x) := by
    apply monotone_of_hasDerivAt_nonneg
      (fun x => (hasDerivAt_id' x).fun_sub (Real.hasDerivAt_arctan x))
    intro x
    change 0 ≤ 1 - 1 / (1 + x ^ 2)
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg x]
  have m₂ : Monotone (fun x : ℝ => Real.arctan x - x + x ^ 3 / 3) := by
    apply monotone_of_hasDerivAt_nonneg (fun x =>
      ((Real.hasDerivAt_arctan x).fun_sub (hasDerivAt_id' x)).fun_add
        ((hasDerivAt_pow 3 x).div_const 3))
    intro x
    change 0 ≤ 1 / (1 + x ^ 2) - 1 + (3 * x ^ 2) / 3
    have hd : 0 < 1 + x ^ 2 := by positivity
    apply (mul_le_mul_iff_left₀ hd).mp
    field_simp
    nlinarith only [sq_nonneg (x ^ 2)]
  have h₁ := m₁ ht
  have h₂ := m₂ ht
  simp only [Real.arctan_zero, sub_self, zero_pow (by decide : 3 ≠ 0), zero_div, add_zero] at h₁ h₂
  rw [abs_of_nonpos (by linarith only [h₁])]
  linarith only [h₂]

/-- A Cartesian estimate shared by the two banks. The y coordinate is `s*k`,
where `s` is the leading bearing and `k` is within `2*m²` of `x`. -/
lemma bearing_close {m x s k : ℝ} (hm : 0 ≤ m) (hm₂ : m ^ 2 ≤ 1 / 10000)
    (hx : 6 / 25 < x) (hs₀ : 0 ≤ s) (hs : s ≤ 2 * m) (hk : 0 ≤ k)
    (hd : |k - x| ≤ 2 * m ^ 2) : |bearing x (s * k) - s| ≤ 26 * m ^ 3 := by
  have hx₀ : 0 < x := by linarith only [hx]
  let t := s * k / x
  have ht₀ : 0 ≤ t := div_nonneg (mul_nonneg hs₀ hk) hx₀.le
  have hdiff : |t - s| ≤ 17 * m ^ 3 := by
    have he : t - s = s * (k - x) / x := by dsimp [t]; field_simp
    rw [he, abs_div, abs_mul, abs_of_nonneg hs₀, abs_of_pos hx₀, div_le_iff₀ hx₀]
    calc
      _ ≤ (2 * m) * (2 * m ^ 2) := mul_le_mul hs hd (abs_nonneg _) (by positivity)
      _ ≤ _ := by
        nlinarith only [mul_le_mul_of_nonneg_right hx.le (pow_nonneg hm 3), pow_nonneg hm 3]
  have ht : t ≤ 3 * m := by
    have hu := (abs_le.mp hdiff).2
    nlinarith only [hs, hu, mul_le_mul_of_nonneg_right hm₂ hm, hm]
  calc
    |bearing x (s * k) - s| ≤ |Real.arctan t - t| + |t - s| := abs_sub_le _ t s
    _ ≤ t ^ 3 / 3 + 17 * m ^ 3 := add_le_add (arctan_cubic ht₀) hdiff
    _ ≤ 26 * m ^ 3 := by nlinarith only [pow_le_pow_left₀ ht₀ ht 3]

/-- A positive lower bound for the sum of the compared radii turns an error
between their squares into an error between the radii. -/
lemma times_abs_sub_le {r t d : ℝ} (hd : 0 ≤ d) (h : d ≤ r + t) :
    d * |r - t| ≤ |r ^ 2 - t ^ 2| := by
  rw [show r ^ 2 - t ^ 2 = (r + t) * (r - t) by ring, abs_mul, abs_of_nonneg (hd.trans h)]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

end Erdos97.Counter.SeedData
