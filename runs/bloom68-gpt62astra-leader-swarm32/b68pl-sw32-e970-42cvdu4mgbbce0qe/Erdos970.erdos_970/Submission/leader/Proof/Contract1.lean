import FormalConjecturesUtil
import Submission.Proof.Tail25

/-! Strict weighted contraction for the quantitative Buchstab error transfer. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology Interval
namespace Contract1

def rate (s : ℝ) : ℝ := Real.exp (-(max 0 (s-3)))
def kernel (u : ℝ) : ℝ := 1/u + 1/u^2
def project (s : ℝ) : ℝ := ∫ u in Ioi (max 2 (s-1)), rate u * kernel u

def ratio (u : ℝ) : ℝ := exp (u-2) * (log (3/u) + 1/u)

private lemma smooth_deriv (t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (fun u : ℝ => -(exp (3-u)/u)) (exp (3-t)*kernel t) t := by
  convert! (((((hasDerivAt_const t (3:ℝ)).sub (hasDerivAt_id t)).exp).div (hasDerivAt_id t) ht).neg) using 1
  · dsimp [kernel]; field_simp; ring

private lemma smooth_lim : Tendsto (fun u : ℝ => -(exp (3-u)/u)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun u : ℝ => exp (3-u)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (by
      apply tendsto_atBot.mpr; intro b; filter_upwards [eventually_ge_atTop (3-b)] with u hu; linarith)
  simpa only [div_eq_mul_inv, neg_zero, zero_mul] using
    (h₁.mul (tendsto_inv_atTop_zero : Tendsto (fun x:ℝ => x⁻¹) _ _)).neg

private lemma rate_low {t : ℝ} (ht : t ≤ 3) : rate t = 1 := by simp [rate, max_eq_left (show t-3≤0 by linarith)]
private lemma rate_high {t : ℝ} (ht : 3 ≤ t) : rate t = exp (3-t) := by
  simp [rate,max_eq_right (show 0 ≤ t-3 by linarith)]

private lemma high {u : ℝ} (hu : 3 ≤ u) :
    ∫ t in Ioi u, rate t * kernel t = exp (3-u)/u := by
  have h_int := integral_Ioi_of_hasDerivAt_of_nonneg' (a:=u) (g' := fun t => exp (3-t)*kernel t)
    (fun t ht => smooth_deriv t (by have := mem_Ici.mp ht; linarith))
    (fun t ht => by have h0 : 0 < t := by have := mem_Ioi.mp ht; linarith
                    unfold kernel; positivity) smooth_lim
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t => exp (3-t)*kernel t)
      (fun t ht => by rw [rate_high (hu.trans (mem_Ioi.mp ht).le)])]
  simpa using h_int

private lemma high_integrable : IntegrableOn (fun t => rate t * kernel t) (Ioi 3) := by
  have h : IntegrableOn (fun t => exp (3-t)*kernel t) (Ioi 3) :=
    integrableOn_Ioi_deriv_of_nonneg' (a := 3) (fun t ht => smooth_deriv t (by have := mem_Ici.mp ht; linarith))
      (fun t ht => by
        have h0 : 0 < t := by have := mem_Ioi.mp ht; linarith
        unfold kernel; positivity) smooth_lim
  exact h.congr_fun (fun t ht => by rw [rate_high (mem_Ioi.mp ht).le]) measurableSet_Ioi

private lemma medium {u : ℝ} (hu : 2 ≤ u) (hu' : u ≤ 3) :
    ∫ t in Ioi u, rate t * kernel t = log (3/u) + 1/u := by
  have hcont : ContinuousOn kernel (Icc u 3) := by
    have hpos (x) (hx : x ∈ Icc u 3) : 0 < x := by have := hx.1;linarith
    exact (continuousOn_const.div₀ continuousOn_id (fun x hx => (hpos x hx).ne')).add
      (continuousOn_const.div₀ (continuousOn_id.pow 2) (fun x hx => pow_ne_zero _ (hpos x hx).ne'))
  have hcont' : ContinuousOn (fun t => rate t * kernel t) (Icc u 3) := by
    exact (by unfold rate;fun_prop : ContinuousOn rate (Icc u 3)).mul hcont
  rw [←Ioc_union_Ioi_eq_Ioi hu',setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hcont'.integrableOn_Icc.mono_set Ioc_subset_Icc_self) high_integrable, high le_rfl]
  rw [setIntegral_congr_fun measurableSet_Ioc (g := kernel) (fun t ht => by simp [rate_low ht.2]),
     ← intervalIntegral.integral_of_le hu']
  have hderiv t (ht : t ∈ Icc u 3) : HasDerivAt (fun y:ℝ => log y - 1/y) (kernel t) t := by
    have hne : t ≠ 0 := by have := ht.1; linarith
    convert! (Real.hasDerivAt_log hne).sub ((hasDerivAt_const t (1:ℝ)).div (hasDerivAt_id t) hne) using 1
    · simp [kernel,div_eq_mul_inv]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu' (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt) (fun t ht => hderiv t ⟨ht.1.le,ht.2.le⟩) (hcont.intervalIntegrable_of_Icc hu'),
    Real.log_div (by norm_num) (by linarith : u ≠ 0)]
  simp;ring

private lemma cmp (u : ℝ) (hu : u ∈ Icc 2 3) : ratio u < 1 := by
  let f (u : ℝ) := exp (u-2)*(4/u-1)
  have ha : StrictAntiOn f (Icc 2 3) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 2 3)
    · change ContinuousOn (fun u:ℝ => exp (u-2)*(4/u-1)) _
      fun_prop (disch := (intro x hx; have := hx.1;linarith))
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := by have := hx.1; linarith
      have hd : HasDerivAt f (-(exp (x-2)*(x-2)^2/x^2)) x := by
        convert! ((((hasDerivAt_id x).sub (hasDerivAt_const x (2:ℝ))).exp).mul
          (((hasDerivAt_const x (4:ℝ)).div (hasDerivAt_id x) hx0.ne').sub (hasDerivAt_const x (1:ℝ)))) using 1
        · dsimp [f]; field_simp; ring
      rw [hd.deriv]; have hx2 : 0 < x-2 := by have := hx.1;linarith
      apply neg_neg_of_pos; positivity
  have hpos : 0 < u := by have := hu.1;linarith
  have hle : ratio u ≤ f u := by
    unfold f ratio
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < 3/u)
    calc _ ≤ (3/u-1)+1/u := by linarith
         _ = _ := by ring
  by_cases h : u=2
  · subst u; simp only [ratio,sub_self,exp_zero,one_mul]
    have h := Real.log_lt_sub_one_of_pos (by norm_num : 0 < (3:ℝ)/2) (by norm_num)
    linarith
  · have hh := ha (show (2:ℝ) ∈ Icc 2 3 by norm_num) hu (lt_of_le_of_ne hu.1 (Ne.symm h))
    exact hle.trans_lt (by norm_num [f] at hh; exact hh)

/-- Strict contraction: y/l factor in Buchstab descent has introduced the term 1/u²
beside the first-order 1/u. -/
theorem strict_transfer : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ s : ℝ, project s ≤ c * rate s := by
  have hc : ContinuousOn ratio (Icc 2 3) := by
    have hpos (x : ℝ) (hx : x ∈ Icc (2:ℝ) 3) : 0 < x := by have := hx.1;linarith
    unfold ratio
    apply (show ContinuousOn (fun u : ℝ => exp (u-2)) (Icc 2 3) by fun_prop).mul
    exact
      (((continuousOn_const.div₀ continuousOn_id (fun x hx => (hpos x hx).ne')).log fun x hx => div_ne_zero (by norm_num) (hpos x hx).ne').add
      (continuousOn_const.div₀ continuousOn_id (fun x hx => (hpos x hx).ne')))
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn (show (Icc (2:ℝ) 3).Nonempty by exact ⟨2,by norm_num⟩) hc
  have hr := cmp u hu
  let c := max (ratio u) (exp 1/3)
  refine ⟨c,lt_of_lt_of_le (by positivity: 0 < exp 1/3) (le_max_right ..),max_lt hr (by have:=Real.exp_one_lt_three;linarith),?_⟩
  intro s
  by_cases hs : s ≤ 3
  · rw [project, max_eq_left (by linarith),medium (by norm_num) (by norm_num),rate_low hs,mul_one]
    exact (show log (3/2)+1/2 = ratio 2 by simp [ratio]).le.trans ((hmax (show (2:ℝ) ∈ Icc 2 3 by norm_num)).trans (le_max_left ..))
  have hs' := le_of_not_ge hs
  rw [project, max_eq_right (by linarith),rate_high hs']
  by_cases h : s ≤ 4
  · rw [medium (by linarith) (by linarith)]
    have hmu : s-1 ∈ Icc (2:ℝ) 3 := ⟨by linarith, by linarith⟩
    have hval : ratio (s-1) ≤ c := (hmax hmu).trans (le_max_left ..)
    rw [ratio,show s-1-2 = -(3-s) by ring, exp_neg] at hval
    exact (inv_mul_le_iff₀ (exp_pos _)).mp hval |>.trans_eq (mul_comm _ _)
  · rw [high (by linarith)]
    have hls : 1/(s-1) ≤ (1:ℝ)/3 := by gcongr; linarith
    have he : exp (3-(s-1)) = exp 1 * exp (3-s) := by rw [← Real.exp_add];ring_nf
    rw [he]
    calc _ = (Real.exp 1 * Real.exp (3-s)) * (1/(s-1)) := by ring
         _ ≤ (Real.exp 1 * Real.exp (3-s)) * (1/3) := mul_le_mul_of_nonneg_left hls (by positivity)
         _ = (Real.exp 1/3) * Real.exp (3-s) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (exp_pos _).le

#print axioms strict_transfer
end Contract1
