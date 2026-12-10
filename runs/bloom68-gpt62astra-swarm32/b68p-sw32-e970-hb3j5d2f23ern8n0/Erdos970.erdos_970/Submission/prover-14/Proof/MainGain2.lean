import FormalConjecturesUtil

/-! # Quantitative gain in the lower linear-sieve main, away from the square

Use only elementary finite-difference inequalities for `log` (no smoothness of the
actual sieve main is assumed). `x` and `y` in `profile x y` are logarithmic coordinates.
-/
namespace MainGain2
open Real
noncomputable section

def profile (x y : ℝ) : ℝ := 2*log (x/y-1)/x

private lemma logdiff_lo {a b : ℝ} (ha : 0<a) (hb : 0<b) : (a-b)/a ≤ log a-log b := by
  rw [←log_div ha.ne' hb.ne']
  convert! one_sub_inv_le_log_of_pos (div_pos ha hb) using 1
  field_simp

private lemma logdiff_hi {a b : ℝ} (ha : 0<a) (hb : 0<b) : log a-log b ≤ (a-b)/b := by
  rw [←log_div ha.ne' hb.ne']
  convert! log_le_sub_one_of_pos (div_pos ha hb) using 1
  field_simp

/-- Gain with fixed cutoff. Both levels remain uniformly inside the increasing part
of the lower curve; using a global upper `L` for both logarithmic levels is allowed. -/
theorem level_gain {x x' y L : ℝ} (hy : 0<y) (hyx : 2*y≤x) (hxs : x≤7/2*y)
    (hxx : x≤x') (hdelta : x'-x≤y/4) (hL : x'≤L) :
    (x'-x)/(2*L^2) ≤ profile x' y - profile x y := by
  have hx : 0<x := by linarith
  have hx' : 0<x' := by linarith
  have hL' : 0<L := hx'.trans_le hL
  have h1 : 0<x/y-1 := by rw [sub_pos, lt_div_iff₀ hy]; linarith
  have h2 : 0<x'/y-1 := by rw [sub_pos,lt_div_iff₀ hy]; linarith
  have h3 : 0<x'-y := by linarith
  have hlog : (x'-x)/(x'-y) ≤ log (x'/y-1)-log (x/y-1) := by
    convert! logdiff_lo h2 h1 using 1
    field_simp; ring
  have hlog1 : log (x/y-1) ≤ 1 := by
    apply (log_le_iff_le_exp h1).2
    have hi : x/y≤7/2 := (div_le_iff₀ hy).2 hxs
    linarith [exp_one_gt_d9]
  have hcmp : (5/4:ℝ)*(x'-y)≤x := by linarith
  have ht : 5/4*(x'-x) ≤ x*(log (x'/y-1)-log (x/y-1)) := by
    calc
      _ ≤ (x/(x'-y))*(x'-x) := mul_le_mul_of_nonneg_right ((le_div_iff₀ h3).2 hcmp) (sub_nonneg.mpr hxx)
      _ = x*((x'-x)/(x'-y)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog hx.le
  have hcmp2 : x*x'≤L^2 := by rw [sq]; exact mul_le_mul (hxx.trans hL) hL hx'.le hL'.le
  calc
    _ ≤ (x'-x)/(2*(x*x')) := div_le_div_of_nonneg_left (sub_nonneg.mpr hxx) (by positivity)
        (by linarith)
    _ ≤ _ := by
      have hp := mul_le_mul_of_nonneg_left hlog1 (sub_nonneg.mpr hxx)
      unfold profile
      generalize ha : log (x/y-1) = a at ht hp ⊢
      generalize hb : log (x'/y-1) = b at ht ⊢
      field_simp
      linarith

private lemma profile' {x y : ℝ} (hy : 0<y) (h : y<x) :
    profile x y = 2*(log (x-y)-log y)/x := by
  rw [profile,show x/y-1=(x-y)/y by field_simp, log_div (sub_pos.mpr h).ne' hy.ne']

/-- Loss when the logarithmic cutoff moves upwards from `y` to `Y` at fixed level `x`.
The caller can supply the appropriate relative lower bounds on level and cutoff. -/
theorem cutoff_loss {x y Y L : ℝ} (hL : 0<L) (hyl : L/10 ≤ y) (hyl' : L/10 ≤ x-Y)
    (hyY : y≤Y) (hy_step : Y-y≤1) : profile x y-profile x Y ≤ 200/L^2 := by
  have hy : 0<y := by linarith
  have hY : 0<Y := hy.trans_le hyY
  have hxY : Y<x := by linarith
  have hx : 0<x := hY.trans hxY
  have hd1 := logdiff_hi (sub_pos.mpr (hyY.trans_lt hxY)) (sub_pos.mpr hxY)
  have hd2 := logdiff_hi hY hy
  have a : (x-y - (x-Y))/(x-Y) ≤ 10/L := (div_le_div_iff₀ (sub_pos.mpr hxY) hL).2 (by
    nlinarith [mul_le_mul_of_nonneg_right hy_step hL.le])
  have b : (Y-y)/y ≤ 10/L := (div_le_div_iff₀ hy hL).2 (by
    nlinarith [mul_le_mul_of_nonneg_right hy_step hL.le])
  have z : 2*(log (x-y)-log y) - 2*(log (x-Y)-log Y) ≤ 40/L := by
    linarith [hd1.trans a,hd2.trans b,show 40/L = 4*(10/L) by ring]
  rw [profile' hy (hyY.trans_lt hxY),profile' hY hxY,←sub_div]
  refine (div_le_div_of_nonneg_right z hx.le).trans ?_
  rw [div_div, div_le_div_iff₀ (mul_pos hL hx) (sq_pos_of_pos hL)]
  nlinarith [mul_le_mul_of_nonneg_right hyl hL.le,mul_le_mul_of_nonneg_right (by linarith : L/5≤x) hL.le]

/-- Abstract local form for the purely level-changing micro replacement. -/
theorem local_main_gain {x x' y m m' C : ℝ} (hC : 0≤C)
    (hy : 0<y) (hyx : 2*y≤x) (hxs : x≤7/2*y) (hxx : x≤x') (hδ : x'-x≤y/4)
    (h_old : |m-profile x y| ≤ C/x^2) (h_new : |m'-profile x' y| ≤ C/x'^2) :
    ((x'-x)/8-2*C)/x^2 ≤ m' - m := by
  have hx : 0<x := by linarith
  have hxp : 0<x' := by linarith
  have H := level_gain hy hyx hxs hxx hδ (L:=2*x) (by linarith)
  have hc := div_le_div_of_nonneg_left hC (sq_pos_of_pos hx) (pow_le_pow_left₀ hx.le hxx 2)
  have e1 := (abs_le.mp h_old).2; have e2 := (abs_le.mp h_new).1
  have hx0 : x≠0 := hx.ne'
  have H' : ((x'-x)/8)/x^2 ≤ profile x' y-profile x y := by convert! H using 1; ring
  rw [sub_div]; linarith [show 2*C/x^2 = 2*(C/x^2) by ring]

/-- Logarithmic geometry in the two-marker dyadic box. `l=log X`, `g=log H`,
`x=log(X/pq)`, `x'=log(X H^.01/(4PQ))`, `y=log q`, `Y=log(2Q)`. -/
structure Geometry (l g x x' y Y : ℝ) : Prop where
  global : 100 ≤ l
  height_lo : 200 ≤ g
  height_hi : g ≤ l/1000
  base_lo : 44/100*l ≤ x
  base_hi : x ≤ 46/100*l
  cut_lo : 15/100*l ≤ y
  cut_hi : y ≤ 16/100*l
  extend_lo : g/100-2 ≤ x'-x
  extend_hi : x'-x ≤ g/100
  round_lo : y≤Y
  round_hi : Y-y≤1

lemma geometry_of_box {X H p q P Q : ℝ} (hX : 0<X) (hH : 0<H)
    (hp : 0<p) (hq : 0<q) (hP : 0<P) (hQ : 0<Q)
    (hL : 100≤log X) (hG : 200≤log H) (hGX : H≤X^(1/1000:ℝ))
    (hp1 : X^(39/100:ℝ)≤p) (hp2 : p≤X^(40/100:ℝ))
    (hq1 : X^(15/100:ℝ)≤q) (hq2 : q≤X^(16/100:ℝ))
    (hbp1 : P≤p) (hbp2 : p≤2*P) (hbq1 : Q≤q) (hbq2 : q≤2*Q) :
    Geometry (log X) (log H) (log (X/(p*q))) (log (X*H^(1/100:ℝ)/(4*(P*Q))))
      (log q) (log (2*Q)) := by
  have gx := log_le_log hH hGX
  have pb1 := log_le_log (rpow_pos_of_pos hX _) hp1
  have pb2 := log_le_log hp hp2
  have qb1 := log_le_log (rpow_pos_of_pos hX _) hq1
  have qb2 := log_le_log hq hq2
  rw [log_rpow hX] at gx pb1 pb2 qb1 qb2
  have pB1 := log_le_log hP hbp1; have pB2 := log_le_log hp hbp2
  have qB1 := log_le_log hQ hbq1; have qB2 := log_le_log hq hbq2
  rw [log_mul two_ne_zero hP.ne'] at pB2; rw [log_mul two_ne_zero hQ.ne'] at qB2
  have hfour : log 4 = 2*log 2 := by rw [show (4:ℝ)=2*2 by norm_num,log_mul two_ne_zero two_ne_zero];ring
  rw [log_div hX.ne' (mul_ne_zero hp.ne' hq.ne'),log_mul hp.ne' hq.ne',
    log_div (by positivity) (by positivity),log_mul hX.ne' (rpow_pos_of_pos hH _).ne', log_rpow hH,
    log_mul (by norm_num : (4:ℝ)≠0) (mul_ne_zero hP.ne' hQ.ne'), log_mul hP.ne' hQ.ne',
    log_mul two_ne_zero hQ.ne',hfour]
  refine ⟨hL,hG,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith [log_two_lt_d9]

/-- Both the old and new cutoff ratios are in a fixed compact subset of `(2,4)`. -/
theorem Geometry.ratios {l g x x' y Y : ℝ} (h : Geometry l g x x' y Y) :
    x/y ∈ Set.Icc (5/2:ℝ) (7/2:ℝ) ∧ x'/Y ∈ Set.Icc (5/2:ℝ) (7/2:ℝ) := by
  rcases h with ⟨hl,hg,hgx,h0,h1,h2,h3,h4,h5,h6,h7⟩
  have hy : 0<y := by linarith
  have hY : 0<Y := by linarith
  simp only [Set.mem_Icc,le_div_iff₀ hy,div_le_iff₀ hy,le_div_iff₀ hY,div_le_iff₀ hY]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

/-- The independent MAIN difference, including dyadic endpoint enlargement and both
`O(log⁻²)` errors. No assumption on *actual* distribution of two-marker rows is used. -/
theorem Geometry.main_gain {l g x x' y Y μ₀ μ₁ C : ℝ} (h : Geometry l g x x' y Y)
    (hC : 0≤C) (h_old : |μ₀-profile x y| ≤ C/x^2) (h_new : |μ₁-profile x' Y| ≤ C/x'^2) :
    (g/200-201-13*C)/l^2 ≤ μ₁-μ₀ := by
  rcases h with ⟨hl,hg,hgx,h0,h1,h2,h3,h4,h5,h6,h7⟩
  have hy : 0<y := by linarith
  have hx : 0<x := by linarith
  have hxx : x≤x' := by linarith
  have hL : 0<l := by linarith
  have a := level_gain hy (show 2*y≤x by linarith) (show x≤7/2*y by linarith) hxx
    (show x'-x≤y/4 by linarith) (show x'≤l by linarith)
  have b := cutoff_loss (x:=x') hL (show l/10 ≤ y by linarith) (by linarith : l/10 ≤ x'-Y) h6 h7
  have hc1 : C/x^2 ≤ (25/4)*C/l^2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hx) (sq_pos_of_pos hL)]
    have hsq := pow_le_pow_left₀ hL.le (show l ≤ 5/2*x by linarith) 2
    nlinarith only [mul_le_mul_of_nonneg_right hsq hC]
  have hc2 := (div_le_div_of_nonneg_left hC (sq_pos_of_pos hx) (pow_le_pow_left₀ hx.le hxx 2)).trans hc1
  have hbound := (abs_le.mp h_old).2.trans hc1
  have hbound' := (abs_le.mp h_new).1.trans' (neg_le_neg hc2)
  have hdiff : (g/100-2)/(2*l^2) ≤ (x'-x)/(2*l^2) := div_le_div_of_nonneg_right h4 (by positivity)
  calc
    _ ≤ (g/100-2)/(2*l^2) - 200/l^2 - (25/4)*C/l^2 - (25/4)*C/l^2 := by
      field_simp; linarith
    _ ≤ μ₁-μ₀ := by linarith

end
end MainGain2
