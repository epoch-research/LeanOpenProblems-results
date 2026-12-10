import Mathlib

/-! The real lifts of the two branches of the circle-intersection correspondence.
The centers are at `0` and `d` with `0 < d < 1`. -/
namespace TwoRings
open Real Set
noncomputable section

def rr (d t : ℝ) := 1 - 2*d*cos t + d^2
def phi (d t : ℝ) := t + π + arctan (d*sin t/(1-d*cos t))
def alp (d t : ℝ) := arccos (sqrt (rr d t)/2)
def branch (d : ℝ) (j : Bool) (t : ℝ) := if j then phi d t + alp d t else phi d t - alp d t
def dp (d t : ℝ) := (1-d*cos t)/rr d t
def da (d t : ℝ) := -(d*sin t)/(sqrt (rr d t) * sqrt (4-rr d t))
def db (d : ℝ) (j : Bool) (t : ℝ) := if j then dp d t + da d t else dp d t - da d t

variable {d : ℝ}

theorem den_pos (h : 0 < d) (h' : d < 1) (t : ℝ) : 0 < 1-d*cos t := by
  nlinarith [mul_nonneg h.le (sub_nonneg.mpr (cos_le_one t))]

theorem rr_pos (h : 0 < d) (h' : d < 1) (t : ℝ) : 0 < rr d t := by
  unfold rr; nlinarith [sq_pos_of_pos (sub_pos.mpr h'), mul_nonneg h.le (sub_nonneg.mpr (cos_le_one t))]

theorem rr_lt_four (h : 0 < d) (h' : d < 1) (t : ℝ) : rr d t < 4 := by
  unfold rr; nlinarith [mul_pos (sub_pos.mpr h') (by linarith : 0 < 3+d), mul_nonneg h.le (by linarith [neg_one_le_cos t] : 0 ≤ 1+cos t)]

theorem den_sq (d t : ℝ) : (1-d*cos t)^2 + (d*sin t)^2 = rr d t := by
  unfold rr; linear_combination d^2 * sin_sq_add_cos_sq t

theorem rr_deriv (d t : ℝ) : HasDerivAt (rr d) (2*d*sin t) t := by
  have H := (((hasDerivAt_const t 1).sub ((hasDerivAt_cos t).const_mul (2*d))).add_const (d^2))
  convert H using 1 <;> first | rfl | ring

theorem phi_deriv (h : 0 < d) (h' : d < 1) (t : ℝ) : HasDerivAt (phi d) (dp d t) t := by
  have H := ((hasDerivAt_id t).add_const π).add
    (((hasDerivAt_sin t).const_mul d).div ((hasDerivAt_const t 1).sub ((hasDerivAt_cos t).const_mul d))
      (den_pos h h' t).ne').arctan
  convert H using 1 <;> try rfl
  dsimp [dp]
  have he : 1 + (d*sin t/(1-d*cos t))^2 = rr d t / (1-d*cos t)^2 := by
    field_simp [(den_pos h h' t).ne']; linarith [den_sq d t]
  rw [he]; field_simp [(den_pos h h' t).ne', (rr_pos h h' t).ne']
  unfold rr
  linear_combination (d^2) * sin_sq_add_cos_sq t

theorem sqrt_rr_lt_two (h : 0 < d) (h' : d < 1) (t : ℝ) : sqrt (rr d t) < 2 := by
  nlinarith [sq_sqrt (rr_pos h h' t).le, rr_lt_four h h' t]

theorem alp_deriv (h : 0 < d) (h' : d < 1) (t : ℝ) : HasDerivAt (alp d) (da d t) t := by
  have h₁ : sqrt (rr d t) / 2 ≠ -1 := by linarith [sqrt_nonneg (rr d t)]
  have h₂ : sqrt (rr d t) / 2 ≠ 1 := by linarith [sqrt_rr_lt_two h h' t]
  have H := (hasDerivAt_arccos h₁ h₂).comp t (((rr_deriv d t).sqrt (rr_pos h h' t).ne').div_const 2)
  convert H using 1 <;> try rfl
  dsimp [da]; rw [show 1 - (sqrt (rr d t)/2)^2 = (4-rr d t)/4 by nlinarith [sq_sqrt (rr_pos h h' t).le],
    sqrt_div (sub_pos.mpr (rr_lt_four h h' t)).le, show sqrt 4 = (2:ℝ) by norm_num]
  ring

theorem branch_deriv (h : 0 < d) (h' : d < 1) (j : Bool) (t : ℝ) : HasDerivAt (branch d j) (db d j t) t := by
  cases j
  · exact (phi_deriv h h' t).sub (alp_deriv h h' t)
  · exact (phi_deriv h h' t).add (alp_deriv h h' t)

theorem abs_da (h : 0 < d) (h' : d < 1) (t : ℝ) :
    |da d t| = d*|sin t|/(sqrt (rr d t) * sqrt (4-rr d t)) := by
  rw [da,abs_div,abs_neg,abs_mul,abs_of_pos h,
     abs_of_nonneg (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))]

theorem abs_da_lt_dp (h : 0 < d) (h' : d < 1) (t : ℝ) : |da d t| < dp d t := by
  let X := sqrt (rr d t); let Y := sqrt (4-rr d t)
  have hX : 0 < X := sqrt_pos.2 (rr_pos h h' t)
  have hY : 0 < Y := sqrt_pos.2 (sub_pos.mpr (rr_lt_four h h' t))
  have sX : X^2=rr d t := sq_sqrt (rr_pos h h' t).le
  have sY : Y^2=4-rr d t := sq_sqrt (sub_pos.mpr (rr_lt_four h h' t)).le
  have pos : 0 < (1-d*cos t)*2 - rr d t := by
    unfold rr; nlinarith [mul_pos (sub_pos.mpr h') (by linarith : 0<1+d)]
  have pos' : 0 < (1-d*cos t)*2 + rr d t := by
    linarith [den_pos h h' t,rr_pos h h' t]
  have he : ((1-d*cos t)*Y)^2 - (d*|sin t| *X)^2 = 4*(1-d*cos t)^2-(rr d t)^2 := by
    rw [mul_pow,mul_pow,mul_pow,sX,sY,sq_abs]
    linear_combination -(rr d t) * den_sq d t
  have H : d*|sin t| *X < (1-d*cos t)*Y := by
    refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (den_pos h h' t).le hY.le) ?_
    nlinarith only [he, mul_pos pos pos']
  rw [abs_da h h']; change d*|sin t|/(X*Y) < (1-d*cos t)/rr d t
  rw [div_lt_div_iff₀ (mul_pos hX hY) (rr_pos h h' t), ←sX]
  nlinarith only [mul_lt_mul_of_pos_right H hX]

theorem db_pos (h : 0 < d) (h' : d < 1) (j : Bool) (t : ℝ) : 0 < db d j t := by
  have ha:=abs_da_lt_dp h h' t
  cases j <;> simp [db] <;> linarith [le_abs_self (da d t),neg_le_abs (da d t)]

theorem fast_deriv (h : 0 < d) (h' : d < 1) (t : ℝ) (hc : 0 ≤ cos t) : 1 < dp d t + |da d t| := by
  let X := sqrt (rr d t); let Y := sqrt (4-rr d t)
  have hX : 0 < X := sqrt_pos.2 (rr_pos h h' t)
  have hY : 0 < Y := sqrt_pos.2 (sub_pos.mpr (rr_lt_four h h' t))
  have sX : X^2=rr d t := sq_sqrt (rr_pos h h' t).le
  have sY : Y^2=4-rr d t := sq_sqrt (sub_pos.mpr (rr_lt_four h h' t)).le
  by_cases hdc : d < cos t
  · have hh : 1 < dp d t := by
      rw [dp,lt_div_iff₀ (rr_pos h h' t)];unfold rr
      nlinarith [mul_pos h (sub_pos.mpr hdc)]
    linarith [abs_nonneg (da d t)]
  have hp : 0 < rr d t - 2*(d-cos t) := by
    unfold rr; nlinarith [mul_pos (sub_pos.mpr h') (show 0 < 1-d+2*cos t by linarith)]
  have hq : 0 < rr d t + 2*(d-cos t) := by linarith [rr_pos h h' t]
  have he : (|sin t| *X)^2 - ((d-cos t)*Y)^2 = (rr d t)^2-4*(d-cos t)^2 := by
    rw [mul_pow,mul_pow,sX,sY,sq_abs];
    have ht : (sin t)^2 + (d-cos t)^2 = rr d t := by unfold rr;linear_combination sin_sq_add_cos_sq t
    linear_combination rr d t * ht
  have H : (d-cos t)*Y < |sin t| *X := by
    refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (abs_nonneg _) hX.le) ?_
    nlinarith only [mul_pos hp hq, he]
  rw [abs_da h h']; change 1 < (1-d*cos t)/rr d t + d*|sin t|/(X*Y)
  have l := mul_lt_mul_of_pos_right H h
  rw [←sX]
  have e : X^2 = 1 - 2*d*cos t + d^2 := sX
  field_simp [hX.ne',hY.ne']
  have e₁ : X^2*Y = (1-2*d*cos t+d^2)*Y := congrArg (· * Y) e
  nlinarith only [l,e₁]

end
end TwoRings


/-! Uniform one-step interval growth for all center separations strictly between 0 and 1. -/
namespace TwoRings
open Real Set
noncomputable section
variable {d : ℝ}

lemma continuous_rr (d : ℝ) : Continuous (rr d) := by unfold rr; fun_prop
lemma continuous_dp (h : 0 < d) (h' : d < 1) : Continuous (dp d) := by
  unfold dp; apply Continuous.div _ (continuous_rr _) (fun t => (rr_pos h h' t).ne'); fun_prop
lemma continuous_da (h : 0 < d) (h' : d < 1) : Continuous (da d) := by
  unfold da; apply Continuous.div
  · fun_prop
  · exact (continuous_sqrt.comp (continuous_rr _)).mul
      (continuous_sqrt.comp (continuous_const.sub (continuous_rr _)))
  · intro t; exact (mul_pos (sqrt_pos.2 (rr_pos h h' t)) (sqrt_pos.2 (sub_pos.mpr (rr_lt_four h h' t)))).ne'

lemma arctan_half {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) : q/2 ≤ arctan q := by
  rcases hq.eq_or_lt with rfl | h
  · simp
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope arctan h continuous_arctan.continuousOn differentiable_arctan.differentiableOn
  rw [(hasDerivAt_arctan _).deriv,arctan_zero,sub_zero,sub_zero,div_eq_div_iff (by positivity) h.ne'] at he
  have h₀ : 0 ≤ arctan q := arctan_nonneg.mpr hq
  have h₁ : x^2 ≤ 1 := by nlinarith only [mul_le_mul_of_nonneg_left (hx.2.le.trans hq') hx.1.le, hx.2.le.trans hq']
  nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]

lemma phi_corr_ge (h : 0 < d) (h' : d < 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π/2) :
    (d/π)*t ≤ arctan (d*sin t/(1-d*cos t)) := by
  have hs : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht (by linarith [pi_pos])
  have hc : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], ht'⟩
  have hb : 0 ≤ d*sin t := mul_nonneg h.le hs
  have H : d*sin t ≤ d*sin t/(1-d*cos t) := by
    apply (le_div_iff₀ (den_pos h h' t)).2
    nlinarith [mul_nonneg hb (mul_nonneg h.le hc)]
  calc
    (d/π)*t = d*(2/π*t)/2 := by ring
    _ ≤ d*sin t/2 := by gcongr; exact mul_le_sin ht ht'
    _ ≤ arctan (d*sin t) := arctan_half hb (by nlinarith [mul_nonneg h.le (sub_nonneg.mpr (sin_le_one t))])
    _ ≤ _ := arctan_strictMono.monotone H

lemma centered_expansion (h : 0 < d) (h' : d < 1) : ∃ lam : ℝ, 1 < lam ∧
    ∀ a b : ℝ, -(π/2) ≤ a → a ≤ b → b ≤ π/2 →
      ∃ j : Bool, lam*(b-a) ≤ branch d j b-branch d j a := by
  let I := Icc (-(π/2)) (π/2)
  let F := fun t => dp d t + |da d t|
  have hF : Continuous F := (continuous_dp h h').add (continuous_da h h').abs
  obtain ⟨v,hv,hv'⟩ := isCompact_Icc.exists_isMinOn (show I.Nonempty from ⟨0,by constructor <;> linarith [pi_pos]⟩) hF.continuousOn
  let lam := min (F v) (1+d/π)
  refine ⟨lam,lt_min (fast_deriv h h' v (cos_nonneg_of_mem_Icc hv)) (by linarith [div_pos h pi_pos]),?_⟩
  intro a b ha hab hb
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have derivBound (j : Bool) (hj : ∀ x ∈ Ioo a b, db d j x = F x) :
      lam*(b-a) ≤ branch d j b-branch d j a := by
    have HD : Differentiable ℝ (branch d j) := fun t => (branch_deriv h h' j t).differentiableAt
    obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope (branch d j) hab HD.continuous.continuousOn HD.differentiableOn
    rw [(branch_deriv h h' j z).deriv,hj _ hz] at he
    have hz' : z∈I := ⟨ha.trans hz.1.le,hz.2.le.trans hb⟩
    exact (le_div_iff₀ (sub_pos.mpr hab)).mp ((min_le_left _ _).trans ((hv' hz').trans_eq he))
  by_cases h₁ : b ≤ 0
  · refine ⟨true, derivBound true ?_⟩
    intro z hz; have hs : sin z ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hz.2]) (by linarith [hz.1,pi_pos])
    have he : 0 ≤ da d z := div_nonneg (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos h.le hs)) (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
    simp [F,db,abs_of_nonneg he]
  by_cases h₂ : 0 ≤ a
  · refine ⟨false,derivBound false ?_⟩
    intro z hz;have hs : 0 ≤ sin z := sin_nonneg_of_nonneg_of_le_pi (by linarith [hz.1]) (by linarith [hz.2, pi_pos])
    have he : da d z ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg h.le hs)) (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
    simp [F,db,abs_of_nonpos he,sub_eq_add_neg]
  have hab' := phi_corr_ge h h' (t := -a) (by linarith) (by linarith)
  simp only [sin_neg,cos_neg,mul_neg,neg_div,arctan_neg] at hab'
  have hb' := phi_corr_ge h h' (t := b) (by linarith) hb
  have he : (1+d/π)*(b-a) ≤ phi d b - phi d a := by unfold phi; nlinarith only [hab',hb']
  have hl : lam*(b-a) ≤ phi d b - phi d a := (mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hab.le)).trans he
  by_cases ht : alp d a ≤ alp d b
  · refine ⟨true,?_⟩; simp [branch];linarith
  · refine ⟨false,?_⟩;simp [branch];linarith

def switch (d : ℝ) (j : Bool) (k : ℤ) (t : ℝ) := branch d j (t+(k:ℝ)*(2*π/3))+π

theorem expansion (h : 0 < d) (h' : d < 1) : ∃ lam : ℝ, 1 < lam ∧
    ∀ a b : ℝ, a ≤ b → b-a ≤ π/3 → ∃ (j : Bool) (k : ℤ),
      lam*(b-a) ≤ switch d j k b - switch d j k a := by
  obtain ⟨lam,hLam,hc⟩ := centered_expansion h h';refine ⟨lam,hLam,?_⟩
  intro a b hab hlen
  let x := ((a+b)/2)/(2*π/3)
  let z : ℤ := ⌊x+1/2⌋
  have hx : (z:ℝ) ≤ x+1/2 := Int.floor_le _
  have hy : x+1/2 < (z:ℝ)+1 := Int.lt_floor_add_one _
  let q := 2*π/3
  have hq : 0 < q := by dsimp [q]; positivity
  have hxq : x*q=(a+b)/2 := by dsimp [x,q];field_simp
  have hzl := mul_le_mul_of_nonneg_right hx hq.le
  have hzr := mul_lt_mul_of_pos_right hy hq
  obtain ⟨j,hj⟩ := hc (a-(z:ℝ)*q) (b-(z:ℝ)*q) (by dsimp [q] at *;nlinarith only [hzl,hxq,hlen])
    (by linarith) (by dsimp [q] at *;nlinarith only [hzr,hxq,hlen])
  refine ⟨j,-z,?_⟩;simpa [switch,q,sub_eq_add_neg,add_assoc] using hj

end
end TwoRings


/-! Exact cross-edges and regularity of the real circle-angle parameterizations. -/
namespace TwoRings
open Real Set Function
noncomputable section
variable {d : ℝ}

def pt (t : ℝ) : ℂ := Circle.exp t
@[simp] lemma pt_re (t : ℝ) : (pt t).re = cos t := by simp [pt, Circle.coe_exp,Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
@[simp] lemma pt_im (t : ℝ) : (pt t).im = sin t := by simp [pt, Circle.coe_exp,Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
@[simp] lemma norm_pt (t : ℝ) : ‖pt t‖ = 1 := Circle.norm_coe _

lemma trig_phi (h : 0<d) (h' : d<1) (t : ℝ) :
    cos (phi d t)=(d-cos t)/sqrt (rr d t) ∧ sin (phi d t)= -(sin t)/sqrt (rr d t) := by
  have hn := den_pos h h' t
  have hr := sqrt_pos.2 (rr_pos h h' t)
  have he : 1 + (d*sin t/(1-d*cos t))^2 = rr d t/(1-d*cos t)^2 := by
    field_simp [hn.ne']; linarith [den_sq d t]
  have he' : sqrt (1 + (d*sin t/(1-d*cos t))^2) = sqrt (rr d t)/(1-d*cos t) := by
    rw [he,sqrt_div (rr_pos h h' t).le, sqrt_sq hn.le]
  have htc : cos (arctan (d*sin t/(1-d*cos t))) = (1-d*cos t)/sqrt (rr d t) := by
    rw [cos_arctan,he'];field_simp [hn.ne',hr.ne']
  have hts : sin (arctan (d*sin t/(1-d*cos t))) = d*sin t/sqrt (rr d t) := by
    rw [sin_arctan,he'];field_simp [hn.ne',hr.ne']
  simp only [phi,cos_add,sin_add,cos_pi,sin_pi,htc,hts]
  constructor <;> field_simp [hn.ne',hr.ne']
  · linear_combination d * sin_sq_add_cos_sq t
  · ring

lemma fiber_total (h : 0<d) (h' : d<1) (t : ℝ) :
    pt t + pt (branch d true t) + pt (branch d false t) = (d:ℂ) := by
  have hh:= trig_phi h h' t; have h₁ : -(1:ℝ) ≤ sqrt (rr d t)/2 := by linarith [sqrt_nonneg (rr d t)]
  have h₂ : sqrt (rr d t)/2 ≤ 1 := by linarith [sqrt_rr_lt_two h h' t]
  have he : cos (alp d t)=sqrt (rr d t)/2 := cos_arccos h₁ h₂
  have hn : sqrt (rr d t)≠0 := (sqrt_pos.2 (rr_pos h h' t)).ne'
  apply Complex.ext
  · simp only [branch,ite_true,Bool.false_eq_true,ite_false,Complex.add_re,pt_re,Complex.ofReal_re,cos_add,cos_sub,he,hh.1]
    field_simp [hn];ring
  · simp only [branch,ite_true,Bool.false_eq_true,ite_false,Complex.add_im,pt_im,Complex.ofReal_im,sin_add,sin_sub,he,hh.2]
    field_simp [hn];ring

lemma cross_edge (h : 0<d) (h' : d<1) (j : Bool) (t : ℝ) :
    ‖(d:ℂ) - pt t - pt (branch d j t)‖ = 1 := by
  have he := fiber_total h h' t
  have he' : (d:ℂ) - pt t - pt (branch d j t) = pt (branch d (!j) t) := by cases j <;> dsimp only [Bool.not] <;> linear_combination -he
  rw [he',norm_pt]

lemma switch_deriv (h : 0<d) (h' : d<1) (j : Bool) (k : ℤ) (t : ℝ) :
    HasDerivAt (switch d j k) (db d j (t+(k:ℝ)*(2*π/3))) t := by
  exact ((branch_deriv h h' j _).comp_add_const _ _).add_const π

lemma switch_shift (d : ℝ) (j : Bool) (k : ℤ) (t : ℝ) :
    switch d j k (t+2*π)=switch d j k t+2*π := by
  let u := t+↑k*(2*π/3)
  have e : t+2*π+↑k*(2*π/3) = u+2*π := by dsimp [u]; ring
  dsimp only [switch];rw [e];change branch d j (u+2*π)+π=(branch d j u+π)+2*π
  cases j <;> simp [branch,phi,alp,rr] <;> ring

lemma switch_surj (h : 0<d) (h' : d<1) (j : Bool) (k : ℤ) : Surjective (switch d j k) := by
  have hc : Continuous (switch d j k) := continuous_iff_continuousAt.mpr (fun t => (switch_deriv h h' j k t).continuousAt)
  have hp : Periodic (fun t => switch d j k t-t) (2*π) := by intro t; dsimp only; rw [switch_shift];ring
  have hc' := hp.compact_of_continuous (by positivity) (hc.sub continuous_id)
  obtain ⟨lo,hlo⟩ := hc'.bddBelow
  obtain ⟨hi,hhi⟩ := hc'.bddAbove
  apply hc.surjective
  · exact Filter.tendsto_atTop.2 (fun y => Filter.eventually_atTop.2 ⟨y-lo,fun t ht => by linarith [hlo (mem_range_self t)]⟩)
  · exact Filter.tendsto_atBot.2 (fun y => Filter.eventually_atBot.2 ⟨y-hi,fun t ht => by linarith [hhi (mem_range_self t)]⟩)

lemma switch_mono (h : 0<d) (h' : d<1) (j : Bool) (k : ℤ) : StrictMono (switch d j k) := by
  apply strictMono_of_deriv_pos; intro t;rw [(switch_deriv h h' _ _ _).deriv]; apply db_pos h h'

end
end TwoRings


/-! Purely topological two-circle exclusion. A binary cover is only required on
closed color traces. At points internal to a trace an exact edge forbids
that color at its other endpoint. No regularity of a chosen spin is needed. -/
namespace TwoRings
open Real Set Function
noncomputable section

structure Spin where
  S : Bool → Set ℝ
  closed : ∀ b, IsClosed (S b)
  cover : ∀ t, ∃ b, t ∈ S b
  avoid : ∀ b t, t ∈ interior (S b) → t+π/3 ∉ S b ∧ t-π/3 ∉ S b

namespace Spin
variable (p : Spin)

lemma flip {b : Bool} {t : ℝ} (ht : t ∉ p.S b) : t ∈ interior (p.S (!b)) := by
  have hn : (p.S b)ᶜ ⊆ p.S (!b) := by
    intro t hh; obtain ⟨c,hc⟩ := p.cover t
    cases c <;> cases b <;> aesop
  apply (interior_mono hn)
  rwa [(p.closed b).isOpen_compl.interior_eq]

lemma step {b : Bool} {t : ℝ} (h : t ∈ interior (p.S b)) :
    t+π/3 ∈ interior (p.S (!b)) ∧ t-π/3 ∈ interior (p.S (!b)) :=
  ⟨p.flip (p.avoid _ _ h).1, p.flip (p.avoid _ _ h).2⟩

lemma rotate {b : Bool} {t : ℝ} (h : t ∈ interior (p.S b)) (k : ℤ) :
    t+(k:ℝ)*(2*π/3) ∈ interior (p.S b) := by
  induction k using Int.induction_on with
  | zero => simpa using h
  | succ i ih =>
    have hh := (p.step (p.step ih).1).1
    simp only [Bool.not_not] at hh
    push_cast at hh ⊢
    ring_nf at hh ⊢
    exact hh
  | pred i ih =>
    have hh := (p.step (p.step ih).2).2
    simp only [Bool.not_not] at hh
    push_cast at hh ⊢
    ring_nf at hh ⊢
    exact hh

lemma antipode {b : Bool} {t : ℝ} (h : t ∈ interior (p.S b)) :
    t+π ∈ interior (p.S (!b)) := by
  have hh := (p.step (p.step (p.step h).1).1).1
  simpa only [Bool.not_not, show t+π/3+π/3+π/3=t+π by ring] using hh

lemma nonempty (b : Bool) : (interior (p.S b)).Nonempty := by
  by_cases h : p.S b = univ
  · simp [h]
  obtain ⟨t,ht⟩ := (Set.ne_univ_iff_exists_notMem _).mp h
  exact ⟨t+π/3, by simpa using (p.step (p.flip ht)).1⟩

lemma cut {a z : ℝ} {b : Bool} (hp : Ioo a z ⊆ interior (p.S b)) : z-a ≤ π/3 := by
  by_contra! hl
  let t := (a+z-π/3)/2
  have ht : t∈Ioo a z := ⟨by dsimp [t];linarith [pi_pos],by dsimp [t];linarith [pi_pos]⟩
  have ht' : t+π/3∈Ioo a z := ⟨by dsimp [t];linarith [pi_pos],by dsimp [t];linarith [pi_pos]⟩
  exact (p.avoid _ _ (hp ht)).1 (interior_subset (hp ht'))

end Spin

/-- Two binary palette covers with a common distinguished color (slot `true`)
are incompatible across the two cross-edge maps. -/
theorem no_crossed_spins {d : ℝ} (hd : 0<d) (hd' : d<1) (p : Bool → Spin)
    (cross : ∀ i j t, t∈interior ((p i).S true) → branch d j t ∉ (p (!i)).S true) : False := by
  obtain ⟨L,hL,hgrow⟩ := expansion hd hd'
  let X := {m : ℝ | ∃ (i : Bool) (a b : ℝ), a < b ∧ Ioo a b ⊆ interior ((p i).S true) ∧ m=b-a}
  have hb : BddAbove X := by
    refine ⟨π/3, ?_⟩; intro m hm; obtain ⟨i,a,b,_,hI,rfl⟩ := hm; exact (p i).cut hI
  obtain ⟨a,b,hab,hI⟩ := isOpen_interior.exists_Ioo_subset ((p false).nonempty true)
  have hₚ : b-a ∈ X := ⟨false,a,b,hab,hI,rfl⟩
  have hs : 0 < sSup X := (sub_pos.mpr hab).trans_le (le_csSup hb hₚ)
  have hl' : 0<L := lt_trans zero_lt_one hL
  have H : sSup X ≤ sSup X / L := by
    apply csSup_le ⟨_,hₚ⟩
    intro m hm; obtain ⟨i,a,b,hab,hI,rfl⟩ := hm
    obtain ⟨j,k,hjk⟩ := hgrow a b hab.le ((p i).cut hI)
    let f := switch d j k
    have hmono : StrictMono f := switch_mono hd hd' j k
    apply (le_div_iff₀ hl').2; rw [mul_comm]; apply hjk.trans
    apply le_csSup hb
    refine ⟨!i, f a, f b, hmono hab, ?_, rfl⟩
    intro s ⟨ha,hb⟩
    obtain ⟨t,rfl⟩ := switch_surj hd hd' j k s
    have ht := hI (show t ∈ Ioo a b from ⟨hmono.lt_iff_lt.mp ha,hmono.lt_iff_lt.mp hb⟩)
    exact (p (!i)).antipode ((p (!i)).flip (cross i j _ ((p i).rotate ht k)))
  have h := (le_div_iff₀ hl').mp H
  nlinarith only [h, mul_pos (sub_pos.mpr hL) hs]

end
end TwoRings


/-! An open arc contained in a hue closure sweeps an open forbidden set by
unit steps transverse to the arc. This is expressed using strict straddling
and the intermediate value theorem, without appealing to curve regularity. -/
namespace TwoRings
open Real Set Function Filter
open scoped Topology
noncomputable section

/-- A (possibly empty) open, unit-distance-free hue class. -/
structure Hue where
  U : Set ℂ
  isOpen : IsOpen U
  free : ∀ ⦃x y⦄, x ∈ U → y ∈ U → ‖x-y‖ ≠ 1

namespace Hue
variable (A : Hue)

lemma safe {x y : ℂ} (hx : x ∈ closure A.U) (hy : y ∈ A.U) : ‖x-y‖ ≠ 1 := by
  intro he
  have hh : ∀ᶠ z in 𝓝 x, z-(x-y)∈A.U := (continuous_id.sub continuous_const).continuousAt (A.isOpen.mem_nhds (by simpa using hy))
  obtain ⟨w,h₁,h₂⟩ := mem_closure_iff_nhds.mp hx _ hh
  exact A.free h₂ h₁ (by simpa using he)

lemma straddle {c : ℝ → ℂ} (hc : Continuous c) {a b l r : ℝ} (ha : a∈Ioo l r) (hb : b∈Ioo l r)
    (hs : Ioo l r ⊆ c ⁻¹' closure A.U) {z : ℂ} (h₁ : ‖z-c a‖<1) (h₂ : 1<‖z-c b‖) : z ∉ closure A.U := by
  have hz : ∀ᶠ w in 𝓝 z, ‖w-c a‖<1 ∧ 1<‖w-c b‖ := by
    apply Eventually.and
    · exact ((continuous_id.sub continuous_const).norm.continuousAt).eventually_lt continuousAt_const h₁
    · exact continuousAt_const.eventually_lt ((continuous_id.sub continuous_const).norm.continuousAt) h₂
  intro h
  obtain ⟨w,⟨ha',hb'⟩,hw⟩ := mem_closure_iff_nhds.mp h _ hz
  obtain ⟨t,ht,he⟩ := isPreconnected_Ioo.intermediate_value ha hb ((continuous_const.sub hc).norm.continuousOn) (show (1:ℝ)∈Icc ‖w-c a‖ ‖w-c b‖ from ⟨ha'.le,hb'.le⟩)
  exact A.safe (hs ht) hw (by rwa [norm_sub_rev])

/-- Interior to an angle trace and at a transverse edge: the other endpoint
cannot be in even the closure of the open hue. -/
lemma straddle_of_deriv {c : ℝ → ℂ} (hc : Continuous c) {t : ℝ} (ht : t∈interior (c ⁻¹' closure A.U))
    {z : ℂ} (he : ‖z-c t‖=1) {v : ℝ} (h' : HasDerivAt (fun s => ‖z-c s‖^2) v t) (hv : v≠0) : z∉closure A.U := by
  obtain ⟨l,r,ht',hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp ht)
  have hn := isOpen_Ioo.mem_nhds ht'
  have h₁ : ∃ a ∈ Ioo l r, ‖z-c a‖<1 := by
    by_contra! h
    apply hv (IsLocalMin.hasDerivAt_eq_zero _ h')
    change ∀ᶠ a in 𝓝 t, ‖z-c t‖^2 ≤ ‖z-c a‖^2
    filter_upwards [hn] with a ha; gcongr; simpa [he] using h a ha
  have h₂ : ∃ b ∈ Ioo l r, 1<‖z-c b‖ := by
    by_contra! h
    apply hv (IsLocalMax.hasDerivAt_eq_zero _ h')
    change ∀ᶠ a in 𝓝 t, ‖z-c a‖^2 ≤ ‖z-c t‖^2
    filter_upwards [hn] with a ha; gcongr; simpa [he] using h a ha
  obtain ⟨a,ha,ha'⟩ := h₁; obtain ⟨b,hb,hb'⟩ := h₂
  exact A.straddle hc ha hb hsub ha' hb'
end Hue

lemma continuous_pt : Continuous pt := continuous_subtype_val.comp Circle.exp.continuous

lemma radial_poly (c : ℂ) (t : ℝ) : ‖c-pt t‖^2 = ‖c‖^2+1-2*(c.re*cos t+c.im*sin t) := by
  simp only [Complex.sq_norm,Complex.normSq_apply, Complex.sub_re, Complex.sub_im, pt_re, pt_im]
  linear_combination sin_sq_add_cos_sq t

private lemma radial_deriv (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s => ‖c-pt s‖^2) (2*(c.re*sin t-c.im*cos t)) t := by
  simp_rw [radial_poly]
  convert (hasDerivAt_const t (‖c‖^2+1)).sub ((((hasDerivAt_cos t).const_mul c.re).add ((hasDerivAt_sin t).const_mul c.im)).const_mul 2) using 1 <;> first | rfl | ring

private lemma radial_nonzero {c : ℂ} {t : ℝ} (h : 0<‖c‖) (h' : ‖c‖<2) (he : ‖c-pt t‖=1) :
    2*(c.re*sin t-c.im*cos t) ≠ 0 := by
  let P := c.re*cos t+c.im*sin t
  let Q := c.re*sin t-c.im*cos t
  have hd : 2*P=‖c‖^2 := by dsimp [P]; linarith [radial_poly c t,show ‖c-pt t‖^2=1 by rw [he];norm_num]
  have hpq : P^2+Q^2=‖c‖^2 := by
    simp only [P,Q,Complex.sq_norm,Complex.normSq_apply]
    linear_combination (c.re^2+c.im^2) * sin_sq_add_cos_sq t
  have hh : 0<‖c‖^2 := sq_pos_of_pos h
  have hh' : ‖c‖^2<4 := by nlinarith only [sq_lt_sq' (by linarith : -(2:ℝ)<‖c‖) h']
  change 2*Q≠0
  intro hz
  have hp : P^2=‖c‖^2 := by rw [show Q=0 by linarith] at hpq; simpa using hpq
  have hh'' := congrArg (fun s : ℝ => s^2) hd
  nlinarith only [hh'',hp, mul_pos hh (sub_pos.mpr hh')]

/-- The oriented unit circle about `x`, in the unit frame `e`. -/
def curve (x e : ℂ) (t : ℝ) := x+e*pt t

lemma continuous_curve (x e : ℂ) : Continuous (curve x e) := continuous_const.add (continuous_const.mul continuous_pt)

lemma norm_curve (x : ℂ) {e : ℂ} (h : ‖e‖=1) (t : ℝ) : ‖curve x e t - x‖=1 := by simp [curve,norm_mul,h]

/-- The requirement `0 < dist(z,x) < 2` is precisely what makes the crossing
of the unit-distance equation at `t` transverse when the two radii are 1. -/
theorem Hue.arc_exclude (A : Hue) {x e z : ℂ} (he : ‖e‖=1) {t : ℝ}
    (ht : t∈interior ((curve x e) ⁻¹' closure A.U))
    (h : 0<‖z-x‖) (h' : ‖z-x‖<2) (hEdge : ‖z-curve x e t‖=1) : z∉closure A.U := by
  let c := (z-x)/e
  have he' : e≠0 := norm_ne_zero_iff.mp (ne_zero_of_eq_one he)
  have hc : c*e=z-x := div_mul_cancel₀ _ he'
  have hn : ‖c‖=‖z-x‖ := by simp [c,norm_div,he]
  have hf (s : ℝ) : ‖z-curve x e s‖=‖c-pt s‖ := by
    calc
      _ = ‖(c-pt s)*e‖ := by rw [sub_mul,hc];congr 1;unfold curve;ring
      _ = _ := by rw [norm_mul,he,mul_one]
  apply A.straddle_of_deriv (continuous_curve x e) ht hEdge
  · simp_rw [hf];apply radial_deriv
  · apply radial_nonzero (hn.symm ▸ h) (hn.symm ▸ h'); rwa [← hf]

end
end TwoRings


/-! Nearby unit circles cannot have closed binary hue covers sharing a hue. -/
namespace TwoRings
open Real Set Function Filter
open scoped Topology
noncomputable section

lemma pt_add (s t : ℝ) : pt (s+t) = pt s * pt t := by simp [pt,Circle.exp_add]

lemma step_chord {e : ℂ} (he : ‖e‖=1) {δ : ℝ} (hs : cos δ=1/2) (x : ℂ) (t : ℝ) :
    ‖curve x e (t+δ)-curve x e t‖=1 := by
  have hh := radial_poly 1 δ
  simp [hs] at hh
  have hh' : ‖pt δ-1‖=1 := by rw [norm_sub_rev];rcases hh with hd|hd;exact hd;linarith [norm_nonneg (1-pt δ)]
  have hm : curve x e (t+δ)-curve x e t = e*(pt t*(pt δ-1)) := by simp only [curve,pt_add];ring
  simp [hm,he,hh']

/-- Every point on the unit rim around `x` is contained in one of the two hue closures. -/
def Cover (A B : Hue) (x : ℂ) : Prop := ∀ z : ℂ, ‖z-x‖=1 → z∈closure A.U ∨ z∈closure B.U

/-- The angular closed-cover spin associated to a binary hue cover. -/
def Cover.spin {A B : Hue} {x e : ℂ} (H : Cover A B x) (he : ‖e‖=1) : Spin where
  S b := (curve x e) ⁻¹' closure (if b then A else B).U
  closed _ := isClosed_closure.preimage (continuous_curve x e)
  cover t := by rcases H _ (norm_curve x he t) with h | h; exact ⟨true,h⟩; exact ⟨false,h⟩
  avoid b t ht := by
    have ht' (δ : ℝ) (hd : cos δ=1/2) := (if b then A else B).arc_exclude he ht
      (by rw [norm_curve x he (t+δ)]; norm_num) (by rw [norm_curve x he (t+δ)];norm_num) (step_chord he hd x t)
    exact ⟨ht' (π/3) cos_pi_div_three,by simpa [sub_eq_add_neg] using ht' (-(π/3)) (by simp [cos_pi_div_three])⟩

private lemma cross_exclude {x y e : ℂ} {d : ℝ} (h : 0<d) (h' : d<1) (he : ‖e‖=1)
    (hv : y-x=e*(d:ℂ)) (A : Hue) {t : ℝ} (j : Bool) (ht : t ∈ interior ((curve x e) ⁻¹' closure A.U)) :
    curve y (-e) (branch d j t) ∉ closure A.U := by
  let u := branch d j t
  have hD : ‖(d:ℂ)‖=d := by simp [Complex.norm_real,abs_of_pos h]
  have hz : curve y (-e) u-x = e*((d:ℂ)-pt u) := by unfold curve;linear_combination hv
  have hN : ‖curve y (-e) u - x‖=‖(d:ℂ)-pt u‖ := by rw [hz,norm_mul,he,one_mul]
  apply A.arc_exclude he ht
  · rw [hN,norm_pos_iff,sub_ne_zero];intro hh; rw [hh,norm_pt] at hD; linarith
  · rw [hN]; linarith [norm_sub_le (d:ℂ) (pt u),norm_pt u,hD]
  · have hcross : curve y (-e) u-curve x e t = e*((d:ℂ)-pt t-pt u) := by unfold curve;linear_combination hv
    rw [hcross,norm_mul,he,one_mul]; exact cross_edge h h' j t

/-- Binary hue covers sharing even a single high hue cannot occur on two
distinct rims whose centers are strictly less than a unit apart. -/
theorem covers_separated {A B C : Hue} {x y : ℂ} (hx : Cover C A x) (hy : Cover C B y) (hn : x≠y) :
    1 ≤ ‖y-x‖ := by
  by_contra! hlt
  let d := ‖y-x‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm)
  let e := (y-x)/(d:ℂ)
  have hd' : (d:ℂ)≠0 := by exact_mod_cast hd.ne'
  have he : ‖e‖=1 := by simp [e,d,Complex.norm_real,sub_ne_zero.mpr hn.symm]
  have he' : ‖-e‖=1 := by simpa using he
  have hv : y-x=e*(d:ℂ) := (div_mul_cancel₀ _ hd').symm
  have hv' : x-y=(-e)*(d:ℂ) := by linear_combination -hv
  let p := fun i : Bool => if i then hy.spin he' else hx.spin he
  apply no_crossed_spins hd hlt p
  intro i j t ht;cases i with
  | false => exact cross_exclude hd hlt he hv C j ht
  | true => change curve x e (branch d j t) ∉ closure C.U
            simpa only [neg_neg] using cross_exclude hd hlt he' hv' C j ht

end
end TwoRings


/-! Triangle roots for closed binary unit-circle palettes. These statements
use the actual open hue supports and the all-binary-on-densely-many-angles
statement; no assumptions on the locations or regularity of the roots. -/
namespace TwoRings
open Set Function Metric
noncomputable section

namespace Roots
abbrev Idx := Fin 5
variable {O : Idx → Hue} {x y : ℂ} {s t : Finset Idx}

/-- Root compatibility test, definitionally the test in `HNCones.Compatible`. -/
def Compat (O : Idx → Hue) (x : ℂ) (a b : Idx) : Prop :=
  ∀ u : ℂ, ‖u‖=1 → ∃ k : Idx, k≠a ∧ k≠b ∧ x+u∈closure (O k).U

/-- No two distinct labels of `s` admit a binary rim list. -/
def Clique (O : Idx → Hue) (x : ℂ) (s : Finset Idx) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a≠b → Compat O x a b

open scoped Classical in
def rare (O : Idx → Hue) (x : ℂ) : Prop :=
  Dense {r : Circle | (Finset.univ.filter (fun i => x+(r:ℂ) ∈ closure (O i).U)).card ≤ 2}

private lemma outside (U L : Finset Idx) (hu : U.card≤2) (hl : 2≤L.card)
    (h : ∀ a∈L, ∀ b∈L, a≠b → ∃ c∈U, c≠a ∧ c≠b) : ∃ i∈U, i∉L := by
  by_contra! H
  obtain ⟨w,huw,hwL,hw⟩ := Finset.exists_subsuperset_card_eq (show U ⊆ L from H) hu hl
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hw
  obtain ⟨c,hcu,hca,hcb⟩ := h a (hwL (by simp)) b (hwL (by simp)) hab
  have hh := huw hcu; simp [hca,hcb] at hh

/-- At all angles, at least one color outside any clique with ≥2 hues appears
in the closed trace. The initially available cardinality bound is only dense. -/
lemma hit_compl (hR : rare O x) (hc : Clique O x s) (hcard : 2 ≤ s.card) :
    ∀ z:ℂ, ‖z-x‖=1 → ∃ i ∉ s, z∈closure (O i).U := by
  classical
  let T := ⋃ i ∈ (sᶜ : Finset Idx), (fun r : Circle => x+(r:ℂ)) ⁻¹' closure (O i).U
  have hT : IsClosed T := sᶜ.finite_toSet.isClosed_biUnion fun i _ => isClosed_closure.preimage (continuous_const.add continuous_subtype_val)
  have hD : Dense T := by
    apply hR.mono;intro r hr
    let U := Finset.univ.filter (fun i => x+(r:ℂ) ∈ closure (O i).U)
    obtain ⟨i,hi,hni⟩ := outside U s hr hcard (by
      intro a ha b hb hne
      obtain ⟨c,hca,hcb,hh⟩ := hc a ha b hb hne _ (Circle.norm_coe r)
      exact ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩,hca,hcb⟩)
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_compl.mpr hni,(Finset.mem_filter.mp hi).2⟩
  intro z hz
  let r : Circle := ⟨z-x,mem_sphere_zero_iff_norm.mpr hz⟩
  obtain ⟨i,hi,hz'⟩ := mem_iUnion₂.mp (hT.closure_subset (hD r))
  refine ⟨i, Finset.mem_compl.mp hi, ?_⟩; change x+(z-x)∈closure (O i).U at hz'; simpa using hz'

lemma clique_cover (hR : rare O x) (hc : Clique O x s) (hcard : 2 ≤ s.card) {a b : Idx} (hh : sᶜ ⊆ {a,b}) : Cover (O a) (O b) x := by
  intro z hz; obtain ⟨i,hi,hz'⟩ := hit_compl hR hc hcard z hz
  rcases Finset.mem_insert.mp (hh (Finset.mem_compl.mpr hi)) with h | h
  · exact Or.inl (h ▸ hz')
  · exact Or.inr (Finset.mem_singleton.mp h ▸ hz')

private lemma pair_ext {T : Finset Idx} {k : Idx} (hc : T.card=2) (hk : k∈T) : ∃ a, T⊆{k,a} := by
  obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp hc
  rcases Finset.mem_insert.mp hk with rfl | h
  · exact ⟨b,by rfl⟩
  · obtain rfl := Finset.mem_singleton.mp h; exact ⟨a,by simp [Finset.pair_comm]⟩

/-- Roots of triangles sharing at least an edge are separated by a unit. -/
theorem triangle_sep (hx : rare O x) (hy : rare O y) (hs : Clique O x s) (ht : Clique O y t)
    (cs : s.card=3) (ct : t.card=3) (he : 2≤(s∩t).card) (hn : x≠y) : 1≤‖y-x‖ := by
  have hu := Finset.card_union_add_card_inter s t
  have hn' : 0<(s∪t)ᶜ.card := by rw [Finset.card_compl,Fintype.card_fin];omega
  obtain ⟨k,hk⟩ := Finset.card_pos.mp hn'
  rw [Finset.compl_union,Finset.mem_inter] at hk
  obtain ⟨a,ha⟩ := pair_ext (by simp [Finset.card_compl,cs] : sᶜ.card=2) hk.1
  obtain ⟨b,hb⟩ := pair_ext (by simp [Finset.card_compl,ct] : tᶜ.card=2) hk.2
  exact covers_separated (clique_cover hx hs (by omega) ha) (clique_cover hy ht (by omega) hb) hn

/-- A four-clique would force the entire circle into the spectator hue. -/
theorem not_four (hr : rare O x) (hc : Clique O x s) (h : s.card=4) : False := by
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (by simp [Finset.card_compl,h] : sᶜ.card=1)
  have H : Cover (O a) (O a) x := clique_cover hr hc (by omega) (by simp [ha])
  let p := H.spin (e:=1) norm_one
  have hs : p.S true=univ := by
    apply Set.eq_univ_of_forall;intro t
    rcases H _ (norm_curve x (e:=1) norm_one t) with hh|hh <;> exact hh
  have hab := (p.avoid true 0 (by simp [hs])).1
  simp [hs] at hab

private lemma finite_of_sep {Q S : Set ℂ} (hQ : IsCompact Q) (hs : S⊆Q)
    (h : ∀ {x y}, x∈S → y∈S → x≠y → 1≤‖y-x‖) : S.Finite := by
  obtain ⟨V,hV,hcover⟩ := Metric.totallyBounded_iff.mp hQ.totallyBounded (1/2) (by norm_num)
  have hp : ∀ v:ℂ, (S∩ball v (1/2)).Subsingleton := by
    intro v x hx y hy; by_contra hne
    have hh := h hx.1 hy.1 hne
    rw [← dist_eq_norm] at hh
    have h₁ := Metric.mem_ball.mp hx.2; have h₂ := Metric.mem_ball.mp hy.2
    linarith [dist_triangle_right y x v]
  apply (hV.biUnion (fun v _ => (hp v).finite)).subset
  intro x hx;obtain ⟨v,hv,hx'⟩ := mem_iUnion₂.mp (hcover (hs hx));exact mem_iUnion₂.mpr ⟨v,hv,hx,hx'⟩

/-- There are only finitely many triangle roots in any compact patch. -/
theorem finite_roots {Q : Set ℂ} (hQ : IsCompact Q) (hR : ∀x∈Q, rare O x) :
    {x∈Q | ∃ s : Finset Idx, s.card=3 ∧ Clique O x s}.Finite := by
  classical
  let X := fun s : Finset Idx => {x∈Q | s.card=3 ∧ Clique O x s}
  have hh (s : Finset Idx) : (X s).Finite := by
    apply finite_of_sep hQ (fun x hx => hx.1)
    intro x y hx hy hn
    exact triangle_sep (hR _ hx.1) (hR _ hy.1) hx.2.2 hy.2.2 hx.2.1 hy.2.1 (by simpa [hx.2.1]) hn
  apply (Set.finite_iUnion hh).subset
  intro x ⟨hx,s,hs,hc⟩;exact Set.mem_iUnion.mpr ⟨s,hx,hs,hc⟩

end Roots
end
end TwoRings
