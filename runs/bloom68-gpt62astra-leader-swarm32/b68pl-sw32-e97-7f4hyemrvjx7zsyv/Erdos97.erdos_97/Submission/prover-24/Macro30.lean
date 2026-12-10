import Mathlib

/-! A three-corner base profile for six multiplicative layers. -/

noncomputable section
namespace TokenMacro
open Complex

/-- The small parameter `k` will be taken in `(0, 1)`. -/
def y (k : ℝ) : ℝ := Real.sqrt ((1 + 3 * k) / (1 - k))

def slope (k : ℝ) : ℝ := -y k * (1 - k) / 2

def normal (k : ℝ) : ℂ := 1 - (slope k : ℂ) * I

def high (k : ℝ) : ℂ := ⟨-(1/2 : ℝ), y k / 2⟩

def low (k : ℝ) : ℂ := ((high k)^2)⁻¹

def ratio (k : ℝ) (i : Fin 6) : ℂ := if i.val % 3 = 0 then low k else high k

def curv (k : ℝ) (i : Fin 6) : ℝ := if i.val % 3 = 0 then k else (1-k)/2

def corner (k : ℝ) (i : Fin 6) : ℂ :=
  if i.val % 3 = 0 then 1 else if i.val % 3 = 1 then low k else (high k)⁻¹

theorem y_sq {k : ℝ} (hk : 0 < k) (hk' : k < 1) :
    (y k)^2 * (1-k) = 1+3*k := by
  have h0 : 0 < 1-k := sub_pos.mpr hk'
  unfold y
  rw [Real.sq_sqrt (by positivity)]
  field_simp

theorem y_sq_gt {k : ℝ} (hk : 0 < k) (hk' : k < 1) : 1 < (y k)^2 := by
  have h := y_sq hk hk'
  have : 0 < 1-k := sub_pos.mpr hk'
  exact (lt_of_mul_lt_mul_right (a := 1-k) (by linarith : 1*(1-k) < (y k)^2*(1-k)) this.le)

@[simp] theorem high_ne (k : ℝ) : high k ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  norm_num [high] at h'

@[simp] theorem low_ne (k : ℝ) : low k ≠ 0 := by simp [low]
@[simp] theorem normal_ne (k : ℝ) : normal k ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  simp [normal] at h'

@[simp] theorem ratio_ne (k : ℝ) (i : Fin 6) : ratio k i ≠ 0 := by
  unfold ratio
  split <;> simp

@[simp] theorem corner_ne (k : ℝ) (i : Fin 6) : corner k i ≠ 0 := by
  unfold corner
  split <;> simp_all only [one_ne_zero, ne_eq, not_false_eq_true]
  split <;> simp

theorem curv_lt_one {k : ℝ} (hk : 0 < k) (hk' : k < 1) (i : Fin 6) :
    curv k i < 1 := by unfold curv; split <;> linarith

theorem high_re_neg (k : ℝ) : (high k).re < 0 := by norm_num [high]

theorem low_re_neg {k : ℝ} (hk : 0 < k) (hk' : k < 1) : (low k).re < 0 := by
  have hy := y_sq_gt hk hk'
  have hneg : ((high k)^2).re < 0 := by
    simp [high, pow_two, Complex.mul_re]; nlinarith
  have hpos : 0 < Complex.normSq ((high k)^2) := Complex.normSq_pos.mpr (by simp)
  rw [low, Complex.inv_re]
  exact div_neg_of_neg_of_pos hneg hpos

theorem ratio_re_neg {k : ℝ} (hk : 0 < k) (hk' : k < 1) (i : Fin 6) :
    (ratio k i).re < 0 := by
  unfold ratio
  split
  · exact low_re_neg hk hk'
  · exact high_re_neg k

private theorem high_profile {k : ℝ} (hk : 0 < k) (hk' : k < 1) :
    1 - (high k)⁻¹ = ((1/(1 - (1-k)/2) : ℝ) : ℂ) * normal k := by
  have hh := high_ne k
  have hden : 1 - (1-k)/2 ≠ 0 := by linarith
  have hden2 : 2 - (1-k) ≠ 0 := by linarith
  have hy := y_sq hk hk'
  apply mul_right_cancel₀ (b := high k) hh
  rw [sub_mul, one_mul, inv_mul_cancel₀ hh]
  apply Complex.ext <;>
    simp only [high, normal, slope, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, zero_mul,mul_zero,mul_one,
      add_zero,sub_zero] <;>
    field_simp <;> nlinarith

private theorem low_profile {k : ℝ} (hk : 0 < k) (hk' : k < 1) :
    1 - (low k)⁻¹ = ((1/(1-k) : ℝ) : ℂ) * normal k := by
  have hden : 1-k ≠ 0 := ne_of_gt (sub_pos.mpr hk')
  have hy := y_sq hk hk'
  rw [low, inv_inv]
  apply Complex.ext <;>
    simp only [high, normal, slope,pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, zero_mul,mul_zero,mul_one,
      add_zero,sub_zero] <;>
    field_simp <;> nlinarith

theorem profile {k : ℝ} (hk : 0 < k) (hk' : k < 1) (i : Fin 6) :
    1 - (ratio k i)⁻¹ = ((1/(1-curv k i) : ℝ) : ℂ) * normal k := by
  by_cases h : i.val % 3 = 0
  · simpa [ratio,curv,h] using low_profile hk hk'
  · simpa [ratio,curv,h] using high_profile hk hk'

theorem corner_next (k : ℝ) (i : Fin 6) :
    corner k (i+1) = corner k i * ratio k i := by
  fin_cases i <;> norm_num [corner,ratio,low,Fin.reduceFinMk,Fin.add_def] <;>
    field_simp

theorem diff_eq {k : ℝ} (hk : 0 < k) (hk' : k < 1) (i : Fin 6) :
    corner k (i+1) - corner k i = ((1/(1-curv k i) : ℝ) : ℂ) *
      (normal k * corner k (i+1)) := by
  calc
    _ = (corner k (i+1)) * (1 - (ratio k i)⁻¹) := by
      rw [corner_next, mul_sub, mul_one, mul_assoc, mul_inv_cancel₀ (ratio_ne k i), mul_one]
    _ = _ := by rw [profile hk hk']; ring

private theorem support_next {k : ℝ} (hk : 0 < k) (hk' : k < 1) (i : Fin 6) :
    ((starRingEnd ℂ) (normal k * corner k i) * (corner k (i+1) - corner k i)).re < 0 := by
  let n := normal k * corner k i
  have hn : n ≠ 0 := mul_ne_zero (normal_ne _) (corner_ne _ _)
  have he : 0 < 1 / (1-curv k i) := one_div_pos.mpr (sub_pos.mpr (curv_lt_one hk hk' i))
  rw [diff_eq hk hk', corner_next]
  have e : (starRingEnd ℂ) n * (((1/(1-curv k i) : ℝ):ℂ) *
      (normal k * (corner k i * ratio k i))) =
      (↑(1/(1-curv k i) : ℝ) * ↑(normSq n) : ℂ) * ratio k i := by
    rw [← Complex.mul_conj]
    dsimp [n]; ring
  change ((starRingEnd ℂ) n * _).re < 0
  rw [e, ← ofReal_mul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  exact mul_neg_of_pos_of_neg (mul_pos he (normSq_pos.mpr hn)) (ratio_re_neg hk hk' _)

private theorem support_back {k : ℝ} (hk : 0 < k) (hk' : k < 1) (i : Fin 6) :
    ((starRingEnd ℂ) (normal k * corner k (i+1)) * (corner k i - corner k (i+1))).re < 0 := by
  let n := normal k * corner k (i+1)
  have hn : n ≠ 0 := mul_ne_zero (normal_ne _) (corner_ne _ _)
  have he : 0 < 1 / (1-curv k i) := one_div_pos.mpr (sub_pos.mpr (curv_lt_one hk hk' i))
  rw [← neg_sub (corner k (i+1)) (corner k i), diff_eq hk hk']
  have e : (starRingEnd ℂ) n * -(((1/(1-curv k i) : ℝ):ℂ) * n) =
      -(↑((1/(1-curv k i)) * normSq n : ℝ) : ℂ) := by
    rw [ofReal_mul, ← Complex.mul_conj]; ring
  change ((starRingEnd ℂ) n * -(_ * n)).re < 0
  rw [e, neg_re, ofReal_re]; exact neg_lt_zero.mpr (mul_pos he (normSq_pos.mpr hn))

theorem corner_congr {k : ℝ} {i j : Fin 6} (h : i.val % 3 = j.val % 3) :
    corner k i = corner k j := by simp [corner,h]

theorem support {k : ℝ} (hk : 0 < k) (hk' : k < 1) (i j : Fin 6)
    (hij : i.val % 3 ≠ j.val % 3) :
    ((starRingEnd ℂ) (normal k * corner k i) * (corner k j - corner k i)).re < 0 := by
  have hcase : j.val%3 = ((i+1):Fin 6).val%3 ∨ i.val%3 = ((j+1):Fin 6).val%3 := by
    revert hij; fin_cases i <;> fin_cases j <;> decide
  rcases hcase with h | h
  · rw [corner_congr h]; exact support_next hk hk' _
  · rw [corner_congr h]; exact support_back hk hk' _

theorem support_of_ne {k : ℝ} (hk : 0 < k) (hk' : k < 1) (i j : Fin 6)
    (hij : corner k i ≠ corner k j) :
    ((starRingEnd ℂ) (normal k * corner k i) * (corner k j - corner k i)).re < 0 :=
  support hk hk' i j (fun he => hij (corner_congr he))

@[simp] theorem prod_ratio (k : ℝ) : ∏ i : Fin 6, ratio k i = 1 := by
  norm_num [Fin.prod_univ_succ, ratio, low, Fin.reduceFinMk]; field_simp

theorem curv_pos {k : ℝ} (hk : 0 < k) (hk' : k < 1) (i : Fin 6) :
    0 < curv k i := by unfold curv; split <;> linarith

theorem one_lt_eta {k : ℝ} (hk : 0 < k) (hk' : k < 1) (i : Fin 6) :
    1 < 1/(1-curv k i) :=
  (lt_div_iff₀ (sub_pos.mpr (curv_lt_one hk hk' i))).mpr (by linarith [curv_pos hk hk' i])

theorem profile_inv {k : ℝ} (hk : 0 < k) (hk' : k < 1) (i : Fin 6) :
    (ratio k i)⁻¹ = (1 - ((1/(1-curv k i) : ℝ) : ℂ)) +
      I * ((1/(1-curv k i) : ℝ) : ℂ) * (slope k : ℂ) := by
  have h := profile hk hk' i
  unfold normal at h
  linear_combination -h

@[simp] theorem ratio_sub_one_ne {k : ℝ} (hk : 0 < k) (hk' : k < 1) (i : Fin 6) :
    ratio k i - 1 ≠ 0 := by
  rw [sub_ne_zero]
  intro hc
  have h := ratio_re_neg hk hk' i
  norm_num [hc] at h

theorem corner_eq_iff {k : ℝ} (hk : 0 < k) (hk' : k < 1) {i j : Fin 6} :
    corner k i = corner k j ↔ i.val % 3 = j.val % 3 := by
  refine ⟨fun heq ↦ ?_, corner_congr⟩
  by_contra hn
  have h := support hk hk' i j hn
  simp [heq] at h

theorem support_ratio {k : ℝ} (hk : 0 < k) (hk' : k < 1) {i j : Fin 6}
    (hij : corner k i ≠ corner k j) :
    ((corner k j / corner k i - 1) / normal k).re < 0 := by
  let N := normal k * corner k i
  let z := corner k j - corner k i
  have hN : N ≠ 0 := mul_ne_zero (normal_ne _) (corner_ne _ _)
  have h0 := support_of_ne hk hk' i j hij
  change ((starRingEnd ℂ) N * z).re < 0 at h0
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add] at h0
  have heq : (corner k j / corner k i - 1) / normal k = z / N := by
    dsimp [z,N]
    field_simp
  rw [heq, Complex.div_re, ← add_div]
  apply div_neg_of_neg_of_pos _ (normSq_pos.mpr hN)
  simpa only [mul_comm] using h0

theorem support_ratio_scaled {k : ℝ} (hk : 0 < k) (hk' : k < 1) {i j : Fin 6}
    {C : ℂ} (hC : C ≠ 0) (hij : C * corner k i ≠ C * corner k j) :
    (((C * corner k j) / (C * corner k i) - 1) / normal k).re < 0 := by
  have hi := fun h ↦ hij (congrArg (C * ·) h)
  simpa [mul_div_mul_left _ _ hC] using support_ratio hk hk' hi

end TokenMacro
