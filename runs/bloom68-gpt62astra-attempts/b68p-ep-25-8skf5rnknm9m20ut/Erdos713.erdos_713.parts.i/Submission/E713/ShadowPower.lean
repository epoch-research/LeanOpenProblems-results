import Submission.E713.ShadowFinite

/-! # Power budgets for the finite distinct-shadow bound -/
namespace E713.Shadow
noncomputable section

/-- With slack `a`, use `r = N^(500a)` and the static overlap cutoff
`T = N^(1/2 - 32a)`. This estimate has no order-dependent cutoffs in the
first-moment hypothesis. -/
theorem close_scale {N a η p S b : ℝ} (hN : 1 ≤ N) (ha : 0 < a) (htiny : a ≤ 1/4000)
    (hη : 1000*a ≤ η) (hc : 1152 ≤ N^a) (hfirst : b ≤ N^(2-η))
    (hS : S/N^2 ≤ p + 2*N^(500*a)*b/N^2)
    (h4 : let D := N^(1/2 + a); let T := N^(1/2 - 32*a); let r := N^(500*a);
      p^4 ≤ 1152*(1/r + D/N + 3*Real.sqrt (15*(2*D/T)^13/r + T*D/N)) + 144*((1+D)/N)) :
    S ≤ N^(2-a) := by
  let P (e : ℝ) := N^e
  let D := P (1/2 + a)
  let T := P (1/2 - 32*a)
  let r := P (500*a)
  have Np : 0 < N := by linarith
  have pp (e) : 0 < P e := Real.rpow_pos_of_pos Np _
  have mono {e f : ℝ} (h : e ≤ f) : P e ≤ P f := Real.rpow_le_rpow_of_exponent_le hN h
  have pm (u v) : P u * P v = P (u+v) := (Real.rpow_add Np ..).symm
  have pd (u v) : P u / P v = P (u-v) := (Real.rpow_sub Np ..).symm
  have pk (u) (k : ℕ) : (P u)^k = P (u*k) := (Real.rpow_mul_natCast Np.le ..).symm
  have p0 : P 0 = 1 := Real.rpow_zero _
  have p1 : P 1 = N := Real.rpow_one _
  have p2 : P 2 = N^2 := by norm_num [P]
  have cnst {c : ℝ} (h : c ≤ 1152) : c ≤ P a := h.trans hc
  have prod {x y u v : ℝ} (hy : 0 ≤ y) (hx : x ≤ P u) (hv : y ≤ P v) : x*y ≤ P (u+v) :=
    (mul_le_mul hx hv hy (pp _).le).trans_eq (pm ..)
  have quot {x u : ℝ} (v : ℝ) (hx : x ≤ P u) : x/P v ≤ P (u-v) :=
    (div_le_div_of_nonneg_right hx (pp _).le).trans_eq (pd ..)
  have plus {x y u : ℝ} (hx : x ≤ P u) (hy : y ≤ P u) : x+y ≤ P (a+u) := by
    calc _ ≤ 2 * P u := by linarith only [hx,hy]
         _ ≤ _ := prod (pp _).le (cnst (by norm_num)) le_rfl
  have d0 : 0 ≤ D := (pp _).le
  have t0 : 0 ≤ T := (pp _).le
  have ratio : 2*D/T ≤ P (34*a) := by
    apply (quot (1/2-32*a) (prod d0 (cnst (by norm_num : (2:ℝ) ≤ 1152)) (le_refl D))).trans
    apply mono; linarith
  have q13 : (2*D/T)^13 ≤ P (442*a) := by
    apply (pow_le_pow_left₀ (by positivity) ratio 13).trans
    rw [pk]; apply mono; norm_num; linarith
  have high : 15*(2*D/T)^13/r ≤ P (-31*a) := by
    apply (quot (500*a) (prod (by positivity) (cnst (by norm_num : (15:ℝ) ≤ 1152)) q13)).trans
    apply mono; linarith
  have low : T*D/N ≤ P (-31*a) := by
    change P (1/2-32*a) * P (1/2+a) / N ≤ _
    rw [pm,← p1,pd]; apply mono; linarith
  have rad := plus high low
  have root : Real.sqrt (15*(2*D/T)^13/r + T*D/N) ≤ P (-15*a) := by
    apply Real.sqrt_le_iff.mpr ⟨(pp _).le,?_⟩
    rw [pk]; apply rad.trans (mono _); norm_num; linarith
  have inv : 1/r ≤ P (-15*a) := by change 1/P (500*a) ≤ _; rw [← p0,pd]; apply mono; linarith
  have deg : D/N ≤ P (-15*a) := by change P (1/2+a)/N ≤ _; rw [← p1,pd]; apply mono; linarith
  have body : 1/r + D/N + 3*Real.sqrt (15*(2*D/T)^13/r + T*D/N) ≤ P (a+(a+(-15*a))) :=
    plus (plus inv deg) (prod (Real.sqrt_nonneg _) (cnst (by norm_num)) root)
  have main := prod (show 0 ≤ 1/r + D/N + 3*Real.sqrt (15*(2*D/T)^13/r + T*D/N) by dsimp only [r]; have := pp (500*a); positivity) hc body
  have aux : (1+D)/N ≤ P (-14*a) := by
    have hh : 1 ≤ D := p0.symm.le.trans (mono (by linarith : 0 ≤ 1/2+a))
    rw [← p1]; apply (quot 1 (plus hh (le_refl D))).trans; apply mono; linarith
  have err := prod (show 0 ≤ (1+D)/N by positivity) (cnst (by norm_num : (144:ℝ) ≤ 1152)) aux
  have tot : p^4 ≤ P ((-2*a)*4) := by
    apply h4.trans
    apply (plus (u := -12*a) (main.trans (mono (by linarith))) (err.trans (mono (by linarith)))).trans
    apply mono; linarith
  have hp : p ≤ P (-2*a) := le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (pp _).le (tot.trans_eq (pk _ 4).symm)
  have discard : 2*r*b/N^2 ≤ P (-2*a) := by
    have hr2 : 2*r ≤ P (a+500*a) := prod (pp _).le (cnst (by norm_num)) le_rfl
    rw [← p2]; apply (quot 2 _).trans (mono (show (a+500*a+(2-η))-2 ≤ -2*a by linarith))
    calc _ ≤ (2*r)*P (2-η) := mul_le_mul_of_nonneg_left hfirst (mul_nonneg (by norm_num) (pp _).le)
         _ ≤ _ := prod (pp _).le hr2 le_rfl
  have hfin : S/N^2 ≤ P (-a) := hS.trans ((plus hp discard).trans (mono (by linarith)))
  calc S ≤ P (-a)*N^2 := (div_le_iff₀ (by positivity)).mp hfin
       _ = P (2-a) := by rw [← p2,pm]; congr 1; ring

end
end E713.Shadow
