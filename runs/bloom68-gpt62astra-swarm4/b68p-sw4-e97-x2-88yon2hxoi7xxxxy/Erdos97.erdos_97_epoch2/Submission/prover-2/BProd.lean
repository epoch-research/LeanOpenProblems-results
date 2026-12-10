import FormalConjecturesUtil

/-! Radial separation of finite products with rapidly shrinking registers. -/
namespace Back97
open scoped BigOperators
noncomputable section

def regScale : ℕ → ℝ
  | 0 => 1/10000
  | n+1 => regScale n ^ 2 / 10^13

lemma regScale_bounds (n : ℕ) : 0 < regScale n ∧ regScale n ≤ 1/10000 := by
  induction n with
  | zero => norm_num [regScale]
  | succ n ih =>
    obtain ⟨hp, hb⟩ := ih
    change 0 < regScale n ^ 2 / 10^13 ∧ regScale n ^ 2 / 10^13 ≤ 1/10000
    constructor
    · positivity
    · nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hb)]

private lemma regSmall (n : ℕ) : 100 * regScale (n+1) < regScale n := by
  obtain ⟨hp,hb⟩ := regScale_bounds n
  change 100 * (regScale n ^ 2 / 10^13) < regScale n
  nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hb)]

private lemma absNear (u : ℂ) {t : ℝ} (h : ‖u-1‖ ≤ t) : ‖u‖ ≤ 1+t := by
  have hh := norm_sub_norm_le u (1 : ℂ)
  simp at hh
  linarith

private lemma prodNoise (x y : ℂ) {t : ℝ} (hx : ‖x-1‖ ≤ t) (hy : ‖y-1‖ ≤ t)
    (hn : ‖x‖ ≤ 2) : ‖star x*y-1‖ ≤ 3*t := by
  calc
    ‖star x * y - 1‖ = ‖star x * (y - 1) + star (x - 1)‖ := by rw [star_sub, star_one]; ring_nf
    _ ≤ ‖star x * (y-1)‖ + ‖star (x-1)‖ := norm_add_le _ _
    _ = ‖x‖ * ‖y-1‖ + ‖x-1‖ := by rw [norm_mul, norm_star, norm_star]
    _ ≤ 3*t := by nlinarith [mul_nonneg (sub_nonneg.mpr hn) (norm_nonneg (y-1))]

private lemma innerNoise (P Q x y : ℂ) {e : ℝ} (hp : ‖P‖ ≤ 2) (hq : ‖Q‖ ≤ 2)
    (hx : ‖x-1‖ ≤ 2*e) (hy : ‖y-1‖ ≤ 2*e) (hxn : ‖x‖ ≤ 2) :
    |(star (P*x) * (Q*y)).re - (star P*Q).re| ≤ 24*e := by
  have hn := prodNoise x y hx hy hxn
  calc
    |(star (P*x) * (Q*y)).re - (star P*Q).re| ≤ ‖star (P*x)*(Q*y) - star P*Q‖ :=
      by simpa only [Complex.sub_re] using Complex.abs_re_le_norm (star (P*x)*(Q*y)-star P*Q)
    _ = ‖star P*Q*(star x*y-1)‖ := by rw [star_mul]; ring_nf
    _ = (‖P‖*‖Q‖)*‖star x*y-1‖ := by rw [norm_mul,norm_mul,norm_star]
    _ ≤ 4*(3*(2*e)) := mul_le_mul (by nlinarith [mul_le_mul hp hq (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]) hn (norm_nonneg _) (by norm_num)
    _ = 24*e := by ring

private lemma ownGap (P x y : ℂ) :
    (star (P*x) * (P*x - P*y)).re = ‖P‖^2 * (star x * (x-y)).re := by
  have h : star (P*x) * (P*x - P*y) = (star P * P) * (star x*(x-y)) := by rw [star_mul]; ring
  rw [h, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.normSq_eq_norm_sq]

private def wordProd {n : ℕ} (F : Fin n → Fin 9 → ℂ) (u : Fin n → Fin 9) := ∏ i, F i (u i)

private theorem prefSupport {n : ℕ} (hm : n ≤ 7) (F : Fin n → Fin 9 → ℂ)
    (width : ∀ i j, ‖F i j - 1‖ < 2 * regScale i.val)
    (gap : ∀ i j k, j ≠ k → (regScale i.val)^2 / 10^9 < (star (F i j) * (F i j-F i k)).re) :
    (∀ u, ‖wordProd F u - 1‖ ≤ n/1000) ∧
    (∀ u v, u ≠ v → 100 * regScale n < (star (wordProd F u) * (wordProd F u - wordProd F v)).re) := by
  induction n with
  | zero =>
    constructor
    · intro u; simp [wordProd]
    · intro u v h; exact (h (Subsingleton.elim _ _)).elim
  | succ n ih =>
    let F' : Fin n → Fin 9 → ℂ := fun i => F i.castSucc
    let r (u : Fin (n+1) → Fin 9) : Fin n → Fin 9 := fun i => u i.castSucc
    let p (u : Fin (n+1) → Fin 9) : ℂ := wordProd F' (r u)
    let x (u : Fin (n+1) → Fin 9) : ℂ := F (Fin.last n) (u (Fin.last n))
    have hfact (u) : wordProd F u = p u * x u := Fin.prod_univ_castSucc _
    obtain ⟨near,sep⟩ := ih (by omega) F' (fun i j => width i.castSucc j) (fun i j k => gap i.castSucc j k)
    have nn : (n:ℝ) ≤ 7 := by exact_mod_cast (show n ≤ 7 by omega)
    have hp (u) : ‖p u‖ ≤ 2 := by have h := absNear (p u) (near (r u)); linarith
    have hl (u) : 1/2 ≤ ‖p u‖ := by
      have h := norm_le_norm_add_norm_sub (p u) 1
      simp only [norm_one] at h
      have h' : ‖p u-1‖ ≤ n/1000 := near (r u)
      linarith
    have hx (u) : ‖x u - 1‖ ≤ 2 * regScale n := (width (Fin.last n) (u (Fin.last n))).le
    have hxn (u) : ‖x u‖ ≤ 2 := by have h := absNear (x u) (hx u); linarith [(regScale_bounds n).2]
    constructor
    · intro u
      rw [hfact]
      calc
        ‖p u*x u-1‖ = ‖p u*(x u-1)+(p u-1)‖ := by ring_nf
        _ ≤ ‖p u‖*‖x u-1‖+‖p u-1‖ := by simpa [norm_mul] using norm_add_le (p u*(x u-1)) (p u-1)
        _ ≤ (↑(n+1):ℝ)/1000 := by
          have hb := mul_le_mul_of_nonneg_right (hp u) (norm_nonneg (x u-1))
          have h' : ‖p u-1‖ ≤ n/1000 := near (r u)
          push_cast
          linarith [hx u, (regScale_bounds n).2]
    · intro u v huv
      rw [hfact,hfact]
      by_cases h : r u = r v
      · have hpq : p u = p v := congrArg (wordProd F') h
        have hk : u (Fin.last n) ≠ v (Fin.last n) := by
          intro contra
          apply huv
          funext i
          exact Fin.lastCases (motive := fun j => u j = v j) contra (fun j => congrFun h j) i
        rw [← hpq, ownGap]
        have gg : (regScale n)^2/10^9 < (star (x u) * (x u-x v)).re := gap (Fin.last n) _ _ hk
        have gn : 0 ≤ (star (x u) * (x u-x v)).re := by nlinarith [sq_nonneg (regScale n)]
        have ll : 1/4 ≤ ‖p u‖^2 := by nlinarith [sq_nonneg (‖p u‖-1/2),hl u]
        change 100 * (regScale n^2 / 10^13) < _
        nlinarith [mul_le_mul_of_nonneg_right ll gn, sq_nonneg (regScale n)]
      · have sep' : 100*regScale n < (star (p u)*(p u-p v)).re := sep (r u) (r v) h
        have s := abs_le.mp (innerNoise (p u) (p u) (x u) (x u) (hp u) (hp u) (hx u) (hx u) (hxn u))
        have t := abs_le.mp (innerNoise (p u) (p v) (x u) (x v) (hp u) (hp v) (hx u) (hx v) (hxn u))
        rw [mul_sub,Complex.sub_re] at sep' ⊢
        linarith [s.1,t.2,regSmall n,(regScale_bounds n).1]

theorem product_support (F : Fin 7 → Fin 9 → ℂ)
    (width : ∀ i j, ‖F i j - 1‖ < 2*regScale i.val)
    (gap : ∀ i j k, j ≠ k → (regScale i.val)^2/10^9 < (star (F i j)*(F i j-F i k)).re) :
    (∀ u v : Fin 7 → Fin 9, u ≠ v → (star (∏ i,F i (u i))*(∏ i,F i (v i))).re <
                      (star (∏ i,F i (u i))*(∏ i,F i (u i))).re) ∧
    (∀ u v : Fin 7 → Fin 9, 0 < (star (∏ i,F i (u i))*(∏ i,F i (v i))).re) := by
  obtain ⟨near,sep⟩ := prefSupport (by decide : 7 ≤ 7) F width gap
  constructor
  · intro u v h
    have hs := sep u v h
    rw [mul_sub,Complex.sub_re] at hs
    change (star (wordProd F u)*wordProd F v).re < (star (wordProd F u)*wordProd F u).re
    linarith [(regScale_bounds 7).1]
  · intro u v
    have hw (b) : ‖wordProd F b-1‖ ≤ 1/10 := by have := near b; norm_num at this; linarith
    have hp : ‖wordProd F u‖ ≤ 2 := by have hh := absNear _ (hw u); linarith
    have hb := prodNoise _ _ (hw u) (hw v) hp
    have hh := (abs_le.mp (Complex.abs_re_le_norm (star (wordProd F u) * wordProd F v - 1))).1
    change 0 < (star (wordProd F u)*wordProd F v).re
    simp only [Complex.sub_re, Complex.one_re] at hh
    linarith

end
end Back97
