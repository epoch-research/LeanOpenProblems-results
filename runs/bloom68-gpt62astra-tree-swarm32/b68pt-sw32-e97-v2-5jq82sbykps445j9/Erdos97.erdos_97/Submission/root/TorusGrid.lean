import Submission.TorusData

/-! # Fixed-point arithmetic for bounding the torus sites -/

namespace Torus97

structure IP where
  x : ℤ
  y : ℤ
  deriving DecidableEq, Repr, Inhabited

/-- Working denominator for the Cartesian coordinates. -/
def scale : ℤ := 10^250

def ipAdd (p q : IP) : IP := ⟨p.x + q.x, p.y + q.y⟩
def ipSub (p q : IP) : IP := ⟨p.x - q.x, p.y - q.y⟩
def ipMul (p q : IP) : IP :=
  ⟨(p.x*q.x-p.y*q.y) / scale, (p.x*q.y+p.y*q.x) / scale⟩

def ipOne : IP := ⟨scale, 0⟩
def ipZero : IP := ⟨0, 0⟩
def ipConj (p : IP) : IP := ⟨p.x,-p.y⟩

noncomputable def cvt (p : IP) : ℂ := ⟨(p.x : ℝ) / (scale:ℝ), (p.y : ℝ) / (scale:ℝ)⟩
private theorem scale_pos : (0:ℤ) < scale := by decide
private theorem scale_posR : (0:ℝ) < (scale:ℝ) := by exact_mod_cast scale_pos

@[simp] theorem cvt_one : cvt ipOne = 1 := by
  apply Complex.ext <;> simp [cvt, ipOne, scale, Complex.one_re, Complex.one_im]

@[simp] theorem cvt_zero : cvt ipZero = 0 := by
  apply Complex.ext <;> simp [cvt, ipZero]

@[simp] theorem cvt_add (p q : IP) : cvt (ipAdd p q) = cvt p + cvt q := by
  apply Complex.ext <;> simp [cvt, ipAdd, add_div]

@[simp] theorem cvt_sub (p q : IP) : cvt (ipSub p q) = cvt p - cvt q := by
  apply Complex.ext <;> simp [cvt, ipSub, sub_div]

@[simp] theorem cvt_conj (p : IP) : cvt (ipConj p) = (starRingEnd ℂ) (cvt p) := by
  apply Complex.ext <;> simp [cvt, ipConj, neg_div]

private theorem truncBound (x : ℤ) :
    |(x : ℝ)/(scale:ℝ)^2 - ((x / scale : ℤ) : ℝ) / (scale:ℝ)| ≤ 1 / (scale:ℝ) := by
  have h0 := Int.ediv_mul_add_emod x scale
  have h : (((x/scale:ℤ):ℝ)*(scale:ℝ) + (↑(x%scale):ℝ)) = x := by exact_mod_cast h0
  have hn : (0:ℝ) ≤ (↑(x%scale):ℝ) := by exact_mod_cast Int.emod_nonneg x scale_pos.ne'
  have hl : (↑(x%scale):ℝ) < (scale:ℝ) := by exact_mod_cast Int.emod_lt_of_pos x scale_pos
  have he : (x : ℝ)/(scale:ℝ)^2 - ((x / scale : ℤ) : ℝ) / (scale:ℝ) = (↑(x%scale):ℝ) / (scale:ℝ)^2 := by
    field_simp [scale_posR.ne']; linarith
  rw [he, abs_of_nonneg (by positivity)]
  calc _ ≤ (scale:ℝ) / (scale:ℝ)^2 := by gcongr
       _ = _ := by field_simp [scale_posR.ne']

theorem mulBound (p q : IP) : ‖cvt p * cvt q - cvt (ipMul p q)‖ ≤ 2/(scale:ℝ) := by
  have h := Complex.norm_le_abs_re_add_abs_im (cvt p * cvt q - cvt (ipMul p q))
  apply h.trans
  have er := truncBound (p.x*q.x-p.y*q.y)
  have ei := truncBound (p.x*q.y+p.y*q.x)
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul] at er ei
  simp only [cvt, ipMul, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  convert add_le_add er ei using 1 <;> ring_nf

/-- Error in the product of two approximate complex numbers. -/
theorem prodError (p q P Q : ℂ) (ep eq bP bq : ℝ) (h1 : ‖p-P‖ ≤ ep) (h2 : ‖q-Q‖ ≤ eq)
    (hp : ‖P‖ ≤ bP) (hq : ‖q‖ ≤ bq) : ‖p*q - P*Q‖ ≤ ep*bq+bP*eq := by
  calc _ = ‖(p - P) * q + P * (q - Q)‖ := by congr 1; ring
       _ ≤ _ := norm_add_le _ _
       _ = _ := by rw [norm_mul, norm_mul]
       _ ≤ _ := add_le_add (mul_le_mul h1 hq (norm_nonneg _) ((norm_nonneg _).trans h1))
          (mul_le_mul hp h2 (norm_nonneg _) ((norm_nonneg _).trans hp))

theorem fixedMulError (p q : ℂ) (P Q : IP) (ep eq bP bq : ℝ) (h1 : ‖p-cvt P‖ ≤ ep)
    (h2 : ‖q-cvt Q‖ ≤ eq) (hp : ‖cvt P‖ ≤ bP) (hq : ‖q‖ ≤ bq) :
    ‖p*q - cvt (ipMul P Q)‖ ≤ ep*bq+bP*eq+2/(scale:ℝ) :=
  (norm_sub_le_norm_sub_add_norm_sub _ (cvt P*cvt Q) _).trans
   (add_le_add (prodError _ _ _ _ _ _ _ _ h1 h2 hp hq) (mulBound _ _))

end Torus97
