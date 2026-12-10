import Submission.Proof.Contract1

/-! Finite strict transfer along a perturbed Euler-product Buchstab mesh. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open MeasureTheory Set Filter Contract1 Real intervalIntegral
open scoped Topology Interval BigOperators
namespace Disc25

private def mass (w : ℝ) : ℝ := rate w * kernel w
private def cut (δ s:ℝ) := max (2-4*δ) (s-1)
private def pot (δ s:ℝ) := ∫ w in Ioi (cut δ s), mass w

def cost (δ : ℝ) : ℝ := (1-δ)⁻¹*(1+δ)^2*exp δ

def charge (m u v:ℝ) : ℝ := if 2 ≤ v then m * (u/v)^2 * rate v else 0

private lemma mass_nn (w:ℝ) (hw:0<w) : 0 ≤ mass w := by
  unfold mass kernel rate; positivity
private lemma mass_ct (b:ℝ) (hb:0<b) : ContinuousOn mass (Ici b) := by
  unfold mass kernel rate
  have h (x:ℝ) (hx:x ∈ Ici b) : 0<x := hb.trans_le hx
  exact (show ContinuousOn (fun w:ℝ=>exp (-max 0 (w-3))) (Ici b) by fun_prop).mul
    ((continuousOn_const.div₀ continuousOn_id (fun x hx=>(h x hx).ne')).add
      (continuousOn_const.div₀ (continuousOn_id.pow 2) (fun x hx=>pow_ne_zero _ (h x hx).ne')))
private lemma ker_two {w:ℝ} (hw:1 ≤ w) : kernel w ≤ 2 := by
  have h := one_div_le_one_div_of_le one_pos hw
  have h' := one_div_le_one_div_of_le one_pos (show (1:ℝ) ≤ w^2 by nlinarith)
  unfold kernel; simp only [one_div]; norm_num at h h'; linarith
private lemma mass_int : IntegrableOn mass (Ioi 1) := by
  have h := (integrableOn_exp_neg_Ioi 1).const_mul (2*exp 3)
  apply Integrable.mono' h ((mass_ct _ one_pos).aestronglyMeasurable measurableSet_Ici |>.mono_set Ioi_subset_Ici_self)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 < t := ht
  have hg : rate t ≤ exp (3-t) := by
    unfold rate; apply exp_le_exp.mpr; have := le_max_right 0 (t-3); linarith
  calc ‖mass t‖ = rate t * kernel t := Real.norm_of_nonneg (mass_nn t (by linarith))
       _ ≤ exp (3-t)*2 := mul_le_mul hg (ker_two ht1.le) (by unfold kernel; positivity) (exp_pos _).le
       _ = (2*exp 3)*exp (-t) := by rw [sub_eq_add_neg, exp_add];ring

private lemma pot_adj {δ s s' : ℝ} (hδ:δ ≤ 1/4) (hs:s' ≤ s) :
    pot δ s' = pot δ s + ∫ w in cut δ s'..cut δ s, mass w := by
  have hh : cut δ s' ≤ cut δ s := max_le_max_left _ (by linarith)
  have hx : (1:ℝ) ≤ cut δ s' := le_trans (by linarith) (le_max_left ..)
  have hx' : (1:ℝ) ≤ cut δ s := hx.trans hh
  unfold pot
  rw [← Ioc_union_Ioi_eq_Ioi hh, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi,
      integral_of_le hh,add_comm]
  · exact mass_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hx))
  · exact mass_int.mono_set (Ioi_subset_Ioi hx')

private lemma pot_nn {δ s:ℝ} (hδ:δ ≤ 1/4) : 0 ≤ pot δ s := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro w hw
  have h₁ := le_max_left (2-4*δ) (s-1); change cut δ s < w at hw
  unfold cut at hw; apply mass_nn; linarith

private lemma pot_le {δ s:ℝ} (h₀:0 ≤ δ) (h₁:δ ≤ 1/4) :
    pot δ s ≤ project s + 8*δ*rate s := by
  let a := cut δ s
  let b := max 2 (s-1)
  have hab : a ≤ b := max_le_max_right _ (by linarith)
  have ha1 : (1:ℝ) ≤ a := le_trans (by linarith) (le_max_left ..)
  have hstep : pot δ s = project s + ∫ x in a..b, mass x := by
    change (∫x in Ioi a, mass x) = (∫x in Ioi b, mass x) + _
    rw [← Ioc_union_Ioi_eq_Ioi hab,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi,integral_of_le hab,add_comm]
    · exact mass_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha1))
    · exact mass_int.mono_set (Ioi_subset_Ioi (ha1.trans hab))
  rw [hstep];apply add_le_add_right
  by_cases hs : 3 ≤ s
  · have h : a=b := by dsimp [a,b,cut];rw [max_eq_right (by linarith),max_eq_right (by linarith)]
    rw [h, integral_same];unfold rate; positivity
  · have hs' : rate s = 1 := by simp [rate,max_eq_left (by linarith : s-3 ≤ 0)]
    have hb' : b=2 := max_eq_left (by linarith)
    have hab' : b-a ≤ 4*δ := by have h := le_max_left (2-4*δ) (s-1); dsimp [a,b,cut];rw [max_eq_left (by linarith : s-1 ≤ 2)];linarith
    calc (∫x in a..b,mass x) ≤ ∫_x in a..b, (2:ℝ) := by
           apply integral_mono_on hab ((mass_ct 1 one_pos).mono (fun x hx => ha1.trans hx.1) |>.intervalIntegrable_of_Icc hab) intervalIntegrable_const
           intro t ht; have ht1 : 1 ≤ t := ha1.trans ht.1
           have hrate : rate t=1 := by simp [rate,max_eq_left (by have h:=ht.2; linarith : t-3 ≤ 0)]
           simp [mass,hrate,ker_two ht1]
         _ ≤ 8*δ*rate s := by rw [intervalIntegral.integral_const,smul_eq_mul,hs']; nlinarith

private lemma rate_le {v w δ:ℝ} (h₀:0 ≤ δ) (h:w - δ ≤ v) : rate v ≤ exp δ*rate w := by
  unfold rate; rw [← exp_add];apply exp_le_exp.mpr
  have hw : max 0 (w-3) ≤ max 0 (v-3)+δ := by
    apply max_le (by have := le_max_left 0 (v-3); linarith)
    have := le_max_right 0 (v-3);linarith
  linarith

private lemma pointwise {u δ m v w:ℝ} (hδ:0 ≤ δ) (hδ':δ ≤ 1/4)
    (hu:2 ≤ u) (_hm:0 ≤ m) (hm':m ≤ δ) (hv:2 ≤ v) (hd:|v-(u-1)| ≤ δ)
    (hw:w ∈ Icc (u*(1-m)-1) (u-1)) :
    u*(v^2)⁻¹*rate v ≤ cost δ * mass w := by
  have hlow : u*(1-δ) ≤ w+1 := by have := hw.1;nlinarith [mul_nonneg (by linarith : 0 ≤ u) (sub_nonneg.mpr hm')]
  have hwpos : 0<w := by nlinarith [mul_nonneg (by linarith : 0 ≤ u-2) (by linarith : 0 ≤ 1-δ)]
  have hvpos : 0<v := by linarith
  have hdep : 0<1-δ := by linarith
  have hr₁ : u ≤ (1-δ)⁻¹ * (w+1) := (le_inv_mul_iff₀ hdep).mpr (by nlinarith)
  have hdiff := abs_le.mp hd
  have hcomp : w ≤ (1+δ)*v := by have := hw.2;nlinarith [mul_nonneg hδ (by linarith : 0 ≤ v-1)]
  have hr₂ : (v^2)⁻¹ ≤ (1+δ)^2*(w^2)⁻¹ := by
    rw [← div_eq_mul_inv,←one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((1+δ)*v-w), mul_nonneg (sub_nonneg.mpr hcomp) (by positivity:0 ≤ (1+δ)*v+w)]
  have hr₃ : rate v ≤ exp δ * rate w := rate_le hδ (by have := hw.2; linarith)
  calc _ ≤ ((1-δ)⁻¹*(w+1))*((1+δ)^2*(w^2)⁻¹)*(exp δ*rate w) := by
           apply mul_le_mul _ hr₃ (by unfold rate;positivity) (by positivity)
           exact mul_le_mul hr₁ hr₂ (by positivity) (by positivity)
       _ = cost δ * mass w := by unfold cost mass kernel; field_simp

private lemma step {u δ m v:ℝ} (hδ:0 ≤ δ) (hδ':δ ≤ 1/4)
    (hu:2 ≤ u) (hm:0 ≤ m) (hm':m ≤ δ) (hd:|v-(u-1)| ≤ δ) :
    charge m u v ≤ cost δ * (pot δ (u*(1-m)) - pot δ u) := by
  have hup : u*(1-m) ≤ u := by nlinarith
  have hcost : 0 ≤ cost δ := by
    unfold cost
    have :0<1-δ := by linarith
    positivity
  rw [pot_adj hδ' hup,add_sub_cancel_left]
  by_cases hv : 2 ≤ v
  · have hdu := abs_le.mp hd
    have hp : 3-δ ≤ u := by linarith
    have hl : 2-4*δ ≤ u*(1-m)-1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hp) (by linarith : 0 ≤ 1-m),mul_nonneg (by linarith : 0 ≤ 3-δ) (sub_nonneg.mpr hm'),sq_nonneg δ]
    rw [charge,if_pos hv,cut,cut,max_eq_right hl,max_eq_right (by linarith : 2-4*δ ≤ u-1)]
    have h1 : u*(1-m)-1 ≤ u-1 := by linarith
    have h2 : 1 ≤ u*(1-m)-1 := by linarith
    have hpoint := integral_mono_on (μ:=volume) h1 (f:=fun _=>u*(v^2)⁻¹*rate v) (g:=fun w=>cost δ*mass w)
      intervalIntegrable_const (((mass_ct 1 one_pos).mono (fun x hx=>h2.trans hx.1)).const_mul _ |>.intervalIntegrable_of_Icc h1)
      (fun x hx=>pointwise hδ hδ' hu hm hm' hv hd hx)
    rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at hpoint
    convert! hpoint using 1; ring
  · rw [charge,if_neg hv]; apply mul_nonneg hcost; apply intervalIntegral.integral_nonneg
    · apply max_le_max_left; linarith
    · intro w hw;apply mass_nn;have h := le_max_left (2-4*δ) (u*(1-m)-1);have := hw.1;dsimp [cut] at *; linarith

/-- Strict contraction holds simultaneously for all nonuniform Euler meshes whose
one-prime shift differs by a sufficiently small constant from one. No asymptotic
quadrature or accumulated cardinality loss is needed. -/
theorem strict_mesh : ∃ δ c : ℝ, 0 < δ ∧ δ < 1/4 ∧ 0 < c ∧ c < 1 ∧
    ∀ (u m v : ℕ → ℝ) (n : ℕ), (∀ j < n, 2 ≤ u j) →
      (∀ j < n, 0 ≤ m j ∧ m j ≤ δ) → (∀ j < n, u (j+1) = u j*(1-m j)) →
      (∀ j < n, |v j-(u j-1)| ≤ δ) →
      ∑ j ∈ Finset.range n, charge (m j) (u j) (v j) ≤ c*rate (u n) := by
  obtain ⟨c,hc,hc',hc''⟩ := strict_transfer
  let f (δ:ℝ) := cost δ*(c+8*δ)
  have hf : ContinuousAt f 0 := by unfold f cost;fun_prop (disch:=norm_num)
  have he : ∀ᶠ δ in 𝓝 (0:ℝ), f δ < 1 := hf.tendsto.eventually_lt_const (by simpa [f,cost] using hc')
  obtain ⟨δ,hδ,hd1,hδ'⟩ := (he.and (eventually_lt_nhds (by norm_num : (0:ℝ)<1/4))).exists_gt
  have hk : 0<cost δ := by
    unfold cost
    have : 0 < 1-δ := by linarith
    positivity
  refine ⟨δ,f δ,hδ,hδ',(mul_pos hk (by linarith)),hd1,?_⟩
  intro u m v n hu hm hmesh hv
  calc _ ≤ ∑ j ∈ Finset.range n, cost δ * (pot δ (u (j+1)) - pot δ (u j)) := by
          apply Finset.sum_le_sum
          intro j hj;have h := Finset.mem_range.mp hj
          rw [hmesh j h];exact step hδ.le hδ'.le (hu j h) (hm j h).1 (hm j h).2 (hv j h)
       _ = cost δ * (pot δ (u n) - pot δ (u 0)) := by
          rw [←Finset.mul_sum, Finset.sum_range_sub (fun i=>pot δ (u i))]
       _ ≤ cost δ * (project (u n) + 8*δ*rate (u n)) := by
          apply mul_le_mul_of_nonneg_left _ hk.le
          exact (sub_le_self _ (pot_nn hδ'.le)).trans (pot_le hδ.le hδ'.le)
       _ ≤ f δ * rate (u n) := by
          rw [show f δ*rate (u n)=cost δ*(c*rate (u n)+8*δ*rate (u n)) by unfold f;ring]
          exact mul_le_mul_of_nonneg_left (add_le_add_left (hc'' _) _) hk.le

/-- Uniform absolute toll for the exponentially smaller local truncation defects. -/
theorem forcing {u m : ℕ → ℝ} (n : ℕ) (hu : ∀ j ≤ n, 2 ≤ u j)
    (hm : ∀ j<n, 0 ≤ m j) (hmesh : ∀ j<n, u (j+1) = u j*(1-m j)) :
    ∑ j ∈ Finset.range n, m j * (u j)^2 * exp (-(2*u j)) ≤ rate (u n) := by
  calc _ ≤ ∑ j ∈ Finset.range n, (exp (-u (j+1)) - exp (-u j)) := by
          apply Finset.sum_le_sum
          intro j hj;have h := Finset.mem_range.mp hj
          let x := u j
          let d := m j*x
          have hd := add_one_le_exp d
          have hh : x*exp (-x) ≤ 1 := by
            rw [exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _)]
            exact (by linarith [add_one_le_exp x])
          have hd' : 0 ≤ d := by dsimp [d,x];exact mul_nonneg (hm j h) (by linarith [hu j h.le])
          have hxeq : u (j+1) = x-d := by rw [hmesh j h];dsimp [x,d]; ring
          rw [hxeq, neg_sub, sub_eq_add_neg d x, exp_add]
          calc m j*(u j)^2*exp (-(2*u j)) = d * exp (-x) * (x*exp (-x)) := by
                 dsimp [x,d]; rw [show -(2*u j) = -u j + -u j by ring,exp_add];ring
               _ ≤ d * exp (-x) := mul_le_of_le_one_right (by positivity) hh
               _ ≤ exp d * exp (-x) - exp (-u j) := by
                 change d*exp (-x) ≤ exp d * exp (-x) - exp (-x)
                 nlinarith [mul_le_mul_of_nonneg_right hd (exp_pos (-x)).le]
       _ = exp (-u n) - exp (-u 0) := Finset.sum_range_sub (fun j=>exp (-u j)) _
       _ ≤ rate (u n) := by
         apply (sub_le_self _ (exp_pos _).le).trans
         unfold rate; apply exp_le_exp.mpr
         rw [neg_le_neg_iff]; exact max_le (by linarith [hu n le_rfl]) (by linarith)

/-- The constant base-case error at child profile parameters below 2 is a source
rather than a recursively amplified contribution. -/
theorem boundary {u m v : ℕ → ℝ} (n : ℕ) (hu : ∀ j ≤ n, 2 ≤ u j)
    (hm : ∀ j<n, 0 ≤ m j) (hmesh : ∀ j<n, u (j+1) = u j*(1-m j))
    (hv : ∀ j<n, |v j-(u j-1)| ≤ 1/4) :
    ∑ j ∈ Finset.range n, (if v j < 2 then m j*(u j/v j)^2 else 0) ≤
      (4*exp 7)*rate (u n) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (forcing n hu hm hmesh) (by positivity: 0 ≤ 4*exp 7))
  rw [Finset.mul_sum];apply Finset.sum_le_sum
  intro j hj;have h := Finset.mem_range.mp hj
  have hmj := hm j h
  have huj := hu j h.le
  split_ifs with hvc
  · have hvj := abs_le.mp (hv j h)
    have hvp : 0<v j := by linarith
    have hi : (v j)^2 ≥ (1:ℝ)/4 := by nlinarith [sq_nonneg (v j-1/2)]
    have hir : ((v j)^2)⁻¹ ≤ 4 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; linarith
    have hex : 1 ≤ exp 7 * exp (-(2*u j)) := by rw [←exp_add,one_le_exp_iff];linarith
    have hm' : 0 ≤ m j*(u j)^2 := by positivity
    calc _ = (m j*(u j)^2) * ((v j)^2)⁻¹ := by rw [div_pow,div_eq_mul_inv];ring
         _ ≤ (m j*(u j)^2) * 4 := mul_le_mul_of_nonneg_left hir hm'
         _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hex hm']
  · positivity

#print axioms strict_mesh
#print axioms forcing
#print axioms boundary
end Disc25
