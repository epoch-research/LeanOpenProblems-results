import Submission.E773.Base

/-! Two-anchor elimination of period ambiguities in the prime-square rectangle.
All comparisons in this module are finite, using real phases modulo integers. -/
noncomputable section
namespace E773.Reciprocal

/-- `x` is within real distance `E` of an integer. -/
def AlmostInt (E x : ℝ) : Prop := ∃ z : ℤ, |x - (z:ℝ)| ≤ E

lemma AlmostInt.mono {E F x : ℝ} (h : AlmostInt E x) (h' : E ≤ F) : AlmostInt F x := by
  obtain ⟨z,hz⟩ := h; exact ⟨z, hz.trans h'⟩

lemma AlmostInt.add {E E' x y : ℝ} (h : AlmostInt E x) (g : AlmostInt E' y) :
    AlmostInt (E + E') (x+y) := by
  obtain ⟨z,hz⟩ := h; obtain ⟨w,hw⟩ := g
  refine ⟨z+w, ?_⟩
  push_cast; rw [show x+y-(z+w : ℝ) = (x-z)+(y-w) by ring]
  exact (abs_add_le ..).trans (add_le_add hz hw)

lemma AlmostInt.neg {E x : ℝ} (h : AlmostInt E x) : AlmostInt E (-x) := by
  obtain ⟨z,hz⟩ := h
  refine ⟨-z, ?_⟩
  simpa only [Int.cast_neg, neg_sub_neg, abs_sub_comm (z:ℝ)] using hz

lemma AlmostInt.sub {E E' x y : ℝ} (h : AlmostInt E x) (g : AlmostInt E' y) :
    AlmostInt (E + E') (x-y) := by simpa [sub_eq_add_neg] using h.add g.neg

lemma AlmostInt.zmul {E x : ℝ} (h : AlmostInt E x) (n : ℤ) :
    AlmostInt (|(n : ℝ)| * E) ((n:ℝ)*x) := by
  obtain ⟨z,hz⟩ := h; refine ⟨n*z,?_⟩
  calc
    _ = |(n:ℝ)| * |x-z| := by push_cast; rw [←mul_sub,abs_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hz (abs_nonneg _)

private lemma zero_cast_of_abs_lt_one {a b : ℤ} (h : |(a:ℝ)-(b:ℝ)|<1) : a=b := by
  apply abs_lt.mp at h
  obtain ⟨h1,h2⟩ := h
  have h3 : (-1:ℤ)<a-b := by exact_mod_cast h1
  have h4 : a-b<(1:ℤ) := by exact_mod_cast h2
  omega

/-- If two prime-square-difference teeth read compatible integers, take their
exact common denominator: the output gains the full size of a tooth. -/
theorem gcd_fine {y1 y2 : ℤ} {z E : ℝ} (hy : y1 ≠ 0)
    (h1 : AlmostInt E ((y1:ℝ)*z)) (h2 : AlmostInt E ((y2:ℝ)*z))
    (hw : (|(y2:ℝ)|+|(y1:ℝ)|)*E < 1) :
    AlmostInt ((Int.gcd y1 y2 : ℝ)*E/|(y1:ℝ)|) ((Int.gcd y1 y2 : ℝ)*z) := by
  obtain ⟨n1,h1⟩ := h1; obtain ⟨n2,h2⟩ := h2
  have hc : y1*n2=y2*n1 := by
    apply zero_cast_of_abs_lt_one
    push_cast
    calc
      _ = |(y2:ℝ)*(y1*z-n1) - (y1:ℝ)*(y2*z-n2)| := by congr 1; ring
      _ ≤ |(y2:ℝ)*(y1*z-n1)| + |(y1:ℝ)*(y2*z-n2)| := abs_sub _ _
      _ ≤ |(y2:ℝ)| * E + |(y1:ℝ)| * E := by simp only [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      _ < _ := by rw [← add_mul]; exact hw
  let b := Int.gcdA y1 y2*n1 + Int.gcdB y1 y2*n2
  have hb : y1*b=(Int.gcd y1 y2:ℤ)*n1 := by
    dsimp [b]; rw [Int.gcd_eq_gcd_ab]
    linear_combination Int.gcdB y1 y2 * hc
  have hb' : (y1:ℝ)*b=(Int.gcd y1 y2:ℝ)*n1 := by exact_mod_cast hb
  refine ⟨b, (le_div_iff₀ (abs_pos.mpr (by exact_mod_cast hy : (y1:ℝ)≠0))).2 ?_⟩
  calc
    _ = |(Int.gcd y1 y2:ℝ)*(y1*z-n1)| := by
      rw [←abs_mul]; congr 1; linear_combination -hb'
    _ ≤ _ := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]; gcongr

/-- Simultaneously lift two anchor readings after the scaled difference has
locked to an integer. Error is paid at one tooth only, divided by its size. -/
theorem bezout_sloper {y1 y2 q : ℤ} {u v T : ℝ} (hy : y1 ≠ 0)
    (h : AlmostInt T ((q:ℝ)*(y2*u-y1*v))) :
    ∃ lam : ℝ, AlmostInt 0 ((y1:ℝ)*lam - (q:ℝ)*(Int.gcd y1 y2 : ℝ)*u) ∧
       AlmostInt ((Int.gcd y1 y2:ℝ)*T/|(y1:ℝ)|) ((y2:ℝ)*lam - (q:ℝ)*(Int.gcd y1 y2 : ℝ)*v) := by
  obtain ⟨k,hk⟩ := h
  let a := -(Int.gcdB y1 y2) * k
  let b := Int.gcdA y1 y2 * k
  let g := Int.gcd y1 y2
  have hb : y2*a - y1*b = -(g:ℤ)*k := by
    dsimp [g,a,b]; rw [Int.gcd_eq_gcd_ab]; ring
  have hb' : (y2:ℝ)*a - (y1:ℝ)*b = -(g:ℝ)*k := by exact_mod_cast hb
  have hy' : (y1:ℝ) ≠ 0 := by exact_mod_cast hy
  use ((q:ℝ)*g*u+a)/y1
  constructor
  · use a; field_simp; simp [g]; ring_nf
  · use b
    apply (le_div_iff₀ (abs_pos.mpr hy')).2
    calc
      _ = |(g:ℝ)*((q:ℝ)*(y2*u-y1*v)-k)| := by
        rw [←abs_mul]; congr 1; field_simp; linear_combination hb'
      _ ≤ _ := by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]; gcongr

end E773.Reciprocal
