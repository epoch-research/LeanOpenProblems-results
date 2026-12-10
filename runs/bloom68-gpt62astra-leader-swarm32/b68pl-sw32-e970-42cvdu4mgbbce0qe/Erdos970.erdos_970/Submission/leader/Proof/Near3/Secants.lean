import Submission.Proof.Near3.Gaps

/-! Secants and uniform exponentially decaying moduli of continuity for the sieve profiles. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace LSGlob
open LSProfile Set MeasureTheory intervalIntegral Real Finset

lemma sF_small {s:ℝ} (hs : 1/2≤ s) (hs3 : s≤3) : s * F s = 2 := by
  by_cases hs' : s≤2
  · exact (base hs hs').2
  have h := (dde (le_of_not_ge hs')).2
  rw [intervalIntegral.integral_congr (g:=fun _ => 0) (fun t ht => by
    rw [uIcc_of_le (by linarith : 1 ≤ s-1)] at ht
    exact (base (by linarith only [ht.1] : 1/2≤t) (by linarith only [ht.2,hs3])).1)] at h
  simpa using h
lemma sf_small {s:ℝ} (hs : 2≤ s) (hs4 : s≤4) : s*f s= 2 * log (s-1) := by
  rw [(dde hs).1]
  rw [intervalIntegral.integral_congr (g:=fun t:ℝ => (2:ℝ)*t⁻¹) (fun t ht => by
    rw [uIcc_of_le (by linarith : 1≤ s-1)] at ht; have h := sF_small (s:=t) (by linarith only [ht.1]) (by linarith only [ht.2,hs4]);
    dsimp only; rw [←div_eq_mul_inv,eq_div_iff (by linarith only [ht.1] : t≠0),mul_comm]; exact h),intervalIntegral.integral_const_mul,integral_inv_of_pos (by norm_num) (by linarith : 0< s-1),div_one]

lemma raw_steps {u e:ℝ} (he : 0≤e) (he' : e<1) (hu : 1/2≤(1-e)*u) :
    ((2<(1-e)*u) → (1-e)*f ((1-e)*u) ≤ f u-e*F (u-1)) ∧
    F u-e*f (u-1) ≤ (1-e)*F ((1-e)*u) := by
  obtain ⟨n,hn⟩ := exists_nat_gt u
  have hu0 : 0<u := pos_of_mul_pos_right (by linarith : 0<(1-e)*u) (by linarith)
  have hN : u≤n+2 := by linarith
  have hx : (1-e)*u≤n+2 := by nlinarith only [hN,mul_nonneg he hu0.le]
  have h1 := lower_step (n:=n) he he' (by norm_num : (0:ℝ)≤1) le_rfl (u:=u)
  have h2 := upper_step (n:=n) he he' (by norm_num : (0:ℝ)≤1) le_rfl hu hN
  rw [f_eq hx,F_eq hx,f_eq hN,F_eq hN,f_eq (show u-1≤n+2 by linarith),F_eq (show u-1≤n+2 by linarith)]
  exact ⟨fun h => h1 h hN, h2⟩

/-- For each exponential weight the gap is bounded after weighting by that exponential. -/
lemma gap_exp (B:ℝ) (hB:0≤B) : ∃ M>0,∀s:ℝ, 1≤ s → F s-f s ≤ M * exp (-B*s) := by
  let M := 4*exp (exp B + 4*B)
  have hM : 0<M := by dsimp [M]; positivity
  refine ⟨M,hM,?_⟩; intro s hs
  by_cases h2 : 2≤ s
  · let n:=⌊s-2⌋₊
    have hns : (n:ℝ)+2≤ s := by dsimp only [n]; linarith only [Nat.floor_le (by linarith : 0≤ s-2)]
    have hsn : s < n+3 := by dsimp only [n]; linarith only [Nat.lt_floor_add_one (s-2)]
    have hgap : F s-f s ≤ 2/(n+1).factorial := by
      have hg := gap_factorial n hns; exact (le_mul_of_one_le_left (sub_nonneg.mpr (ordered (by linarith : 1/2≤ s)).le) hs).trans hg
    apply le_trans hgap
    have hsum := Real.sum_le_exp_of_nonneg (exp_pos B).le (n+2)
    have ht := Finset.single_le_sum (s:=Finset.range (n+2)) (f:=fun i:ℕ => (exp B)^i/i.factorial) (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self (n+1)))
    have hf : 0<((n+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (n+1)
    have hx := (div_le_iff₀ hf).mp (ht.trans hsum)
    rw [←exp_nat_mul,Nat.cast_add_one] at hx
    have hpos : 0<exp (B*((n:ℝ)+1)) := exp_pos _
    calc 2/((n+1).factorial:ℝ) ≤ 2*(exp (exp B) / exp (((n:ℝ)+1)*B)) := by
          have ha := (div_le_div_iff₀ hf (exp_pos (((n:ℝ)+1)*B))).mpr (show (2:ℝ)*exp (((n:ℝ)+1)*B) ≤ (2*exp (exp B))*((n+1).factorial:ℝ) by linarith only [hx]); simpa only [mul_div_assoc] using ha
         _ ≤ M*exp (-B*s) := by
           dsimp only [M]; rw [←exp_sub,mul_assoc,←exp_add]; have := exp_le_exp.mpr (show exp B-((n:ℝ)+1)*B ≤ exp B+4*B+-B*s by nlinarith only [mul_nonneg (sub_nonneg.mpr hsn.le) hB,hB]); linarith [exp_pos (exp B+4*B+-B*s)]
  · have h1 : F s≤2 := by
      have h1 := (base (by norm_num : (1:ℝ)/2≤1) (by norm_num)).2
      simpa only [one_mul] using (anti_F (show (1:ℝ)/2≤1 by norm_num) (by linarith : 1/2≤ s) hs |>.trans_eq (by simpa only [one_mul] using h1))
    have hm : 1≤exp (exp B+4*B+-B*s) := one_le_exp (by nlinarith only [exp_pos B,mul_nonneg (show 0≤4-s by linarith) hB]); dsimp only [M]; rw [mul_assoc,←exp_add]; linarith only [h1,(nonneg s).1,hm]


/-- Classical additive secant control from the DDE beyond two. The same profile gap at the
left child bounds both the positive lower and negative upper profile changes. -/
lemma secant_bounds {x y : ℝ} (hx : 2≤x) (hy : x≤y) :
    y*(f y-f x) ≤ (y-x)*(F (x-1)-f (x-1)) ∧
    y*(F x-F y) ≤ (y-x)*(F (x-1)-f (x-1)) := by
  have hx' : 1/2≤x-1 := by linarith
  have hx2 : 1/2≤x := by linarith
  have hxv : x-1≤y-1 := by linarith
  have hL := integral_add_adjacent_intervals (cont_f.intervalIntegrable 1 (x-1)) (cont_f.intervalIntegrable (x-1) (y-1)) (μ:=volume)
  have hU := integral_add_adjacent_intervals (cont_F.intervalIntegrable 1 (x-1)) (cont_F.intervalIntegrable (x-1) (y-1)) (μ:=volume)
  have hLF : (∫t in x-1..y-1,F t) ≤ (y-x)*F (x-1) := by
    have hh := integral_mono_on (μ:=volume) hxv (cont_F.intervalIntegrable ..) (continuous_const (y:=F (x-1)) |>.intervalIntegrable ..) (fun t ht => anti_F hx' (hx'.trans ht.1) ht.1)
    simpa only [intervalIntegral.integral_const,smul_eq_mul,sub_sub_sub_cancel_right] using hh
  have hlf : (y-x)*f (x-1) ≤ ∫t in x-1..y-1,f t := by
    have hh := integral_mono_on (μ:=volume) hxv (continuous_const (y:=f (x-1)) |>.intervalIntegrable ..) (cont_f.intervalIntegrable ..) (fun t ht => mono_f hx' (hx'.trans ht.1) ht.1)
    simpa only [intervalIntegral.integral_const,smul_eq_mul,sub_sub_sub_cancel_right] using hh
  obtain ⟨h,f1⟩ := dde hx; obtain ⟨h',f2⟩ := dde (hx.trans hy)
  constructor
  · nlinarith only [hU,h,h',hLF,mul_le_mul_of_nonneg_left (mono_f hx' hx2 (sub_le_self _ zero_le_one)) (sub_nonneg.mpr hy)]
  · nlinarith only [hL,f1,f2,hlf,mul_le_mul_of_nonneg_left (anti_F hx' hx2 (sub_le_self _ zero_le_one)) (sub_nonneg.mpr hy)]

lemma decay_slope (B:ℝ) (hB:0≤B) : ∃M>0,∀x y:ℝ, 1/2≤x → x≤y →
    |f y-f x| ≤ M*exp (-B*x)*(y-x) ∧ |F y-F x| ≤ M*exp (-B*x)*(y-x) := by
  obtain ⟨K,hK,hKB⟩ := gap_exp B hB
  let M := K*exp B + 8*exp (2*B)
  have hM : 0<M := by dsimp [M]; positivity
  have upper {x y:ℝ} (hx:2≤x) (hy:x≤y) : f y-f x≤M*exp (-B*x)*(y-x) ∧ F x-F y≤M*exp (-B*x)*(y-x) := by
    obtain ⟨hl,hu⟩ := secant_bounds hx hy
    have hlow := mono_f (show 1/2≤x by linarith) (by linarith : 1/2≤y) hy
    have hupp := anti_F (show 1/2≤x by linarith) (by linarith : 1/2≤y) hy
    have hG := hKB (x-1) (by linarith)
    have hG' : F (x-1)-f (x-1) ≤ M*exp (-B*x) := by
      apply hG.trans; rw [show -B*(x-1) = B+ -B*x by ring,exp_add, ←mul_assoc]; gcongr; dsimp only [M]; exact le_add_of_nonneg_right (by positivity)
    have hmain := mul_le_mul_of_nonneg_right hG' (sub_nonneg.mpr hy)
    constructor <;> nlinarith only [hmain,hl,hu,mul_nonneg (show 0≤y-1 by linarith) (sub_nonneg.mpr hlow),mul_nonneg (show 0≤y-1 by linarith) (sub_nonneg.mpr hupp)]
  have lower {x y:ℝ} (hx : 1/2≤x) (hy:x≤y) (hz:y≤2) : f y-f x≤M*exp (-B*x)*(y-x) ∧ F x-F y≤M*exp (-B*x)*(y-x) := by
    obtain ⟨hux,hux'⟩ := base hx (hy.trans hz); obtain ⟨huy,huy'⟩ := base (hx.trans hy) hz
    have h8 : 8≤M*exp (-B*x) := by
      have hM0 : 8*exp (2*B)≤M := by dsimp only [M]; exact le_add_of_nonneg_left (by positivity)
      apply le_trans _ (mul_le_mul_of_nonneg_right hM0 (exp_pos _).le); rw [mul_assoc,←exp_add]; nlinarith only [one_le_exp (show 0≤2*B+-B*x by nlinarith only [mul_nonneg (sub_nonneg.mpr (hy.trans hz)) hB])]
    have hh := mul_le_mul_of_nonneg_right h8 (sub_nonneg.mpr hy)
    rw [hux,huy,sub_self]; constructor
    · exact le_trans (by linarith only [hy]) hh
    · suffices hh' : F x-F y = (2/(x*y))*(y-x) by rw [hh']; apply le_trans _ hh; gcongr; apply (div_le_iff₀ (mul_pos (by linarith) (by linarith))).mpr; nlinarith only [mul_le_mul hx (hx.trans hy) (by norm_num : (0:ℝ)≤1/2) (by linarith : 0≤x)]
      field_simp [show x≠0 by linarith,show y≠0 by linarith]; nlinarith only [congrArg (y*·) hux',congrArg (x*·) huy']
  refine ⟨M,hM,?_⟩; intro x y hx hy
  rw [abs_of_nonneg (sub_nonneg.mpr (mono_f hx (hx.trans hy) hy)),abs_of_nonpos (sub_nonpos.mpr (anti_F hx (hx.trans hy) hy)),neg_sub]
  by_cases hx2 : 2≤x
  · exact upper hx2 hy
  by_cases hy2 : y≤2
  · exact lower hx hy hy2
  obtain ⟨h1,h2⟩ := lower hx (le_of_lt (lt_of_not_ge hx2)) le_rfl
  obtain ⟨h3,h4⟩ := upper (le_rfl (a:=(2:ℝ))) (le_of_lt (lt_of_not_ge hy2))
  have he : exp (-B*2) ≤ exp (-B*x) := exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith only [hx2]) (neg_nonpos.mpr hB))
  have hcmp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hM.le) (show 0≤y-2 by linarith)
  constructor <;> nlinarith only [h1,h2,h3,h4,hcmp]


lemma backward_secants {u x:ℝ} (hx : 2≤x) (hu : x≤u) :
    (u-x)*F (u-1) ≤ u*f u-x*f x ∧ u*F u-x*F x ≤ (u-x)*f (u-1) := by
  have hxv : x-1≤u-1 := by linarith
  have hL := integral_add_adjacent_intervals (cont_f.intervalIntegrable 1 (x-1)) (cont_f.intervalIntegrable (x-1) (u-1)) (μ:=volume)
  have hU := integral_add_adjacent_intervals (cont_F.intervalIntegrable 1 (x-1)) (cont_F.intervalIntegrable (x-1) (u-1)) (μ:=volume)
  obtain ⟨ha,hb⟩ := dde hx; obtain ⟨hc,hd⟩ := dde (hx.trans hu)
  have h1 := integral_mono_on (μ:=volume) hxv (cont_f.intervalIntegrable ..) (continuous_const (y:=f (u-1)) |>.intervalIntegrable ..)
    (fun t ht => mono_f (by linarith only [ht.1,hx] : 1/2≤t) (by linarith : 1/2≤u-1) ht.2)
  have h2 := integral_mono_on (μ:=volume) hxv (continuous_const (y:=F (u-1)) |>.intervalIntegrable ..) (cont_F.intervalIntegrable ..)
    (fun t ht => anti_F (by linarith only [ht.1,hx] : 1/2≤t) (by linarith : 1/2≤u-1) ht.2)
  simp only [intervalIntegral.integral_const, smul_eq_mul,sub_sub_sub_cancel_right] at h1 h2
  constructor <;> linarith

lemma shift_control : ∃D≥(0:ℝ), ∀{u v:ℝ}, 2≤u → |v-(u-1)| ≤ 1/4 →
    |f v-f (u-1)| ≤ D*exp (-(2*u))*|v-(u-1)| ∧ |F v-F (u-1)| ≤ D*exp (-(2*u))*|v-(u-1)| := by
  obtain ⟨M,hM,h⟩ := decay_slope 2 (by norm_num)
  refine ⟨M*exp 3,by positivity,?_⟩; intro u v hu hv
  have h0 := abs_le.mp hv
  have hsmall (z:ℝ) (hz : u-3/2≤z) : M*exp (-2*z) ≤ M*exp 3*exp (-(2*u)) := by
    rw [mul_assoc,←exp_add]; gcongr; linarith
  rcases le_total v (u-1) with hle|hle
  · obtain ⟨hl,hh⟩ := h v (u-1) (by linarith only [hu,h0.1]) hle
    have hsup := mul_le_mul_of_nonneg_right (hsmall v (by linarith)) (sub_nonneg.mpr hle)
    rw [abs_sub_comm (f v),abs_sub_comm (F v),abs_sub_comm v,abs_of_nonneg (sub_nonneg.mpr hle)]
    exact ⟨hl.trans hsup,hh.trans hsup⟩
  · obtain ⟨hl,hh⟩ := h (u-1) v (by linarith) hle
    have hsup := mul_le_mul_of_nonneg_right (hsmall (u-1) (by linarith)) (sub_nonneg.mpr hle)
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact ⟨hl.trans hsup,hh.trans hsup⟩

end LSGlob
#print axioms LSGlob.shift_control
