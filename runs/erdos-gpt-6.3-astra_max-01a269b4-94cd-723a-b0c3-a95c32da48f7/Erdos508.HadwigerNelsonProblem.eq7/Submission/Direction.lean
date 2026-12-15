import FormalConjecturesUtil

/-! # A coordinate on the circle and two successive steps

Almost every pair of direction parameters has a differentiable local inverse
as a function of the difference of the two unit vectors. This lets us pull
back full-measure sets without any formula for a convolution density.
-/

namespace Erdos508.Average.Direction
open MeasureTheory Filter Topology Set
noncomputable section

def u (t : ℝ) : ℂ := ⟨(1-t^2)/(1+t^2), (2*t)/(1+t^2)⟩

def arg (w : ℂ) := w.im / (1+w.re)

lemma cont : Continuous u := by
  unfold u; simp only [Complex.mk_eq_add_mul_I]
  fun_prop (disch := intros; positivity)

lemma norm (t : ℝ) : ‖u t‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,u,Complex.normSq_mk]
  field_simp
  ring

lemma re (t : ℝ) : 1 + (u t).re = 2/(1+t^2) := by
  simp only [u];field_simp;ring

lemma left_inv (t : ℝ) : arg (u t) = t := by
  rw [arg,re]
  simp only [u];field_simp

lemma inj : Function.Injective u := Function.LeftInverse.injective left_inv

lemma right_inv (w : ℂ) (hw : ‖w‖ = 1) (he : 1 + w.re ≠ 0) : u (arg w) = w := by
  have e := Complex.normSq_eq_norm_sq w
  rw [hw,Complex.normSq_apply] at e
  apply Complex.ext <;> simp only [u,arg] <;> field_simp
  · linear_combination (-1 - w.re) * e
  · linear_combination -w.im * e

lemma dense {w : ℂ} (hw : ‖w‖ = 1) : w ∈ closure (range u) := by
  by_cases e : 1+w.re = 0
  · have hre : w.re = -1 := by linarith
    have h := Complex.normSq_eq_norm_sq w
    rw [hw,Complex.normSq_apply,hre] at h
    have him : w.im = 0 := by nlinarith
    let v (s : ℝ) : ℂ := ⟨(s^2-1)/(s^2+1), (2*s)/(s^2+1)⟩
    have hc : Continuous v := by
      simp only [v,Complex.mk_eq_add_mul_I]
      fun_prop (disch := intros; positivity)
    rw [show w = v 0 by apply Complex.ext <;> simp [hre,him,v]]
    apply mem_closure_of_tendsto (hc.continuousAt (x := 0) |>.continuousWithinAt
      (s := {(0:ℝ)}ᶜ))
    filter_upwards [self_mem_nhdsWithin] with s hs
    have ne : s ≠ 0 := hs
    refine ⟨1/s,?_⟩
    apply Complex.ext <;> simp only [u,v] <;> field_simp
  · exact subset_closure ⟨arg w,right_inv w hw e⟩

-- At an ordinary point of the difference map, recover both parameters.
def discr (z : ℂ) := 1 / (z.re^2 + z.im^2) - 1/4

def branch (a : ℝ) (z : ℂ) : ℂ := (⟨-1/2, a * Real.sqrt (discr z)⟩ : ℂ) * z

def undo (a : ℝ) (z : ℂ) : ℂ :=
  (arg (branch a z) : ℂ) + ↑(arg (branch a z+z)) * Complex.I

lemma inverse {s t : ℝ} (hne : u s ≠ u t) (hopp : u s ≠ -u t) :
    let z := u s - u t
    ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ undo a z = (t:ℂ) + (s:ℂ)*Complex.I ∧
      DifferentiableAt ℝ (undo a) z := by
  let z := u s - u t
  have nz : z ≠ 0 := sub_ne_zero.mpr hne
  let w := u t / z
  have p : w*z = u t := div_mul_cancel₀ _ nz
  have q : (w+1)*z = u s := by rw [add_mul,one_mul,p]; unfold z;abel
  have l : ‖w+1‖ = ‖w‖ := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr nz)
    rw [← norm_mul,← norm_mul,p,q,norm,norm]
  have e : w.re = -1/2 := by
    have h : (w+1).re*(w+1).re + (w+1).im*(w+1).im = w.re*w.re + w.im*w.im := by
      rw [← Complex.normSq_apply,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq,l]
    simp only [Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,add_zero] at h
    linarith
  have nn : w.im ≠ 0 := by
    intro h
    have a : w+1 = -w := by apply Complex.ext <;> simp [e,h] <;> norm_num
    exact hopp (by rw [← q,a,neg_mul,p])
  have b : discr z = w.im ^ 2 := by
    have hn : ‖w‖ ^ 2 = 1 / ‖z‖ ^ 2 := by simp [w,norm]
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,e] at hn
    unfold discr
    simp only [pow_two]
    linarith
  obtain ⟨a,ha,he⟩ : ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ a*Real.sqrt (discr z) = w.im := by
    rw [b,Real.sqrt_sq_eq_abs]
    rcases lt_or_gt_of_ne nn with h|h
    · exact ⟨-1,Or.inr rfl,by rw [abs_of_neg h];ring⟩
    · exact ⟨1,Or.inl rfl,by rw [abs_of_pos h,one_mul]⟩
  have hb : branch a z = u t := by rw [branch,show (⟨-1/2,a*Real.sqrt (discr z)⟩ : ℂ) = w by apply Complex.ext <;> simp [e,he],p]
  have hb' : branch a z + z = u s := by rw [hb];unfold z;abel
  refine ⟨a,ha,?_,?_⟩
  · change undo a z = _
    rw [undo,hb',hb,left_inv,left_inv]
  · have nz' : z.re^2 + z.im^2 ≠ 0 := by
      simp only [pow_two,← Complex.normSq_apply,Ne,Complex.normSq_eq_zero];exact nz
    have db : DifferentiableAt ℝ (branch a) z := by
      have ds : discr z ≠ 0 := by rw [b];exact pow_ne_zero _ nn
      have eq (w) : branch a w = ((↑(-1/2:ℝ) : ℂ) + ↑(a * Real.sqrt (discr w)) * Complex.I) * w := by
        unfold branch;congr 1;apply Complex.ext <;> simp
      simp_rw [funext eq]
      have dd : DifferentiableAt ℝ discr z := by unfold discr; fun_prop (disch := assumption)
      fun_prop (disch := assumption)
    have a₁ : 1+(branch a z).re ≠ 0 := by rw [hb,re]; positivity
    have a₂ : 1+(branch a z+z).re ≠ 0 := by rw [hb',re]; positivity
    change DifferentiableAt ℝ (undo a) z
    have diff (w : ℂ) (e : 1+w.re ≠ 0) : DifferentiableAt ℝ (fun x => (arg x : ℂ)) w :=
      by
        have di : DifferentiableAt ℝ (fun z : ℂ => 1+z.re) w :=
          (differentiableAt_const _).add Complex.differentiable_re.differentiableAt
        have da : DifferentiableAt ℝ arg w := by
          unfold arg
          simp_rw [div_eq_mul_inv]
          exact Complex.differentiable_im.differentiableAt.mul (di.inv e)
        exact Complex.differentiable_ofReal.differentiableAt.comp w da
    exact ((diff _ a₁).comp z db).add
      (((diff _ a₂).comp z (f := fun v => branch a v + v) (db.add differentiableAt_id)).mul (differentiableAt_const _))

lemma pull_null {p : ℂ → Prop} (h : ∀ᵐ z, p z) (g : ℂ → ℂ) :
    ∀ᵐ t : ℝ, ∀ᵐ s : ℝ, ∀ z, DifferentiableAt ℝ g z →
      g z = (t:ℂ) + (s:ℂ)*Complex.I → p z := by
  let S := {z | ¬ p z ∧ DifferentiableAt ℝ g z}
  have nh : volume S = 0 := measure_mono_null (fun _ hz => hz.1) (ae_iff.mp h)
  have e := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (f := g) (fun _ hz => hz.2.differentiableWithinAt) nh
  have ne : ∀ᵐ z, z ∉ g '' S := ae_iff.mpr (by simp only [not_not];exact e)
  have le := (Complex.volume_preserving_equiv_real_prod.symm _).quasiMeasurePreserving.ae ne
  have a : ∀ᵐ t : ℝ, ∀ᵐ s : ℝ, (t:ℂ) + (s:ℂ)*Complex.I ∉ g '' S := by
    have r := Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) le
    simpa only [Complex.measurableEquivRealProd_symm_apply,Complex.mk_eq_add_mul_I] using r
  filter_upwards [a] with t ht
  filter_upwards [ht] with s hs z dz gz
  by_contra h'
  exact hs ⟨z,⟨h',dz⟩,gz⟩

lemma difference_ae {p : ℂ → Prop} (h : ∀ᵐ z, p z) (x : ℂ) :
    ∀ᵐ t : ℝ, ∀ᵐ s : ℝ, p (x-u t+u s) := by
  have h' := (quasiMeasurePreserving_add_left volume x).ae h
  filter_upwards [pull_null h' (undo 1), pull_null h' (undo (-1))] with t h₁ h₂
  have a (w : ℂ) : ∀ᵐ s, u s ≠ w := by
    apply ae_iff.mpr
    simp only [not_not]
    apply Subsingleton.measure_zero
    exact fun i hi j hj => inj (Eq.trans hi (Eq.symm hj))
  filter_upwards [a (u t),a (-u t),h₁,h₂] with s ne op q₁ q₂
  obtain ⟨r,hr,e,d⟩ := inverse ne op
  rw [show x-u t+u s = x+(u s-u t) by abel]
  rcases hr with rfl|rfl
  · exact q₁ _ d e
  · exact q₂ _ d e

end
end Erdos508.Average.Direction
