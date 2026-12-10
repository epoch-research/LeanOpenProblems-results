import Mathlib
/-! If an arc of the unit circle belongs to the closure of an open colour, that arc forbids its translate by every transverse unit direction. -/
namespace HN508.Tangent
open Set Filter Topology Complex
noncomputable section

def arcArm (e : ℝ) (w : ℂ) : ℂ := w * (⟨1/2,e*Real.sqrt (1/Complex.normSq w - 1/4)⟩ : ℂ)

private lemma arm_norm {e : ℝ} {w : ℂ} (he : e^2=1) (hw : 0<Complex.normSq w)
    (hw' : Complex.normSq w < 4) : ‖arcArm e w‖=1 ∧ ‖w-arcArm e w‖=1 := by
 have hnn : 0≤1/Complex.normSq w-1/4 := by apply sub_nonneg.mpr; exact (one_div_le_one_div_of_le hw hw'.le)
 have hs := Real.sq_sqrt hnn
 let r := Real.sqrt (1/Complex.normSq w - 1/4)
 have hn (s : ℝ) (he' : s^2=1) : Complex.normSq (⟨1/2,s*r⟩:ℂ)=1/Complex.normSq w := by
   change (1/2:ℝ)*(1/2)+(s*Real.sqrt (1/Complex.normSq w - 1/4))*(s*Real.sqrt (1/Complex.normSq w - 1/4)) = _; linear_combination s^2*hs + (1/Complex.normSq w-1/4)*he'
 have hr : w - arcArm e w = w * (⟨1/2,(-e)*r⟩:ℂ) := by
   change w - w * (⟨1/2,e*r⟩:ℂ) = w * (⟨1/2,(-e)*r⟩:ℂ)
   conv_lhs => lhs; rw [←mul_one w]
   rw [← mul_sub]; congr 1
   apply Complex.ext <;> simp <;> ring
 have H : ‖arcArm e w‖=1 := by rw [Complex.norm_def,arcArm,Complex.normSq_mul,hn e he]; field_simp <;> norm_num
 refine ⟨H,?_⟩; rw [hr,Complex.norm_def,Complex.normSq_mul,hn (-e) (by simpa using he)]; field_simp <;> norm_num

private lemma sqnorm_one {u : ℂ} (hu : ‖u‖=1) : Complex.normSq u=1 := by rw [← Complex.sq_norm,hu];norm_num

private lemma arms_at {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1) (h1 : v≠u) (h2 : v≠-u) :
    ∃ e : ℝ, e^2=1 ∧ arcArm e (u+v)=u ∧ 0<Complex.normSq (u+v) ∧ Complex.normSq (u+v)<4 := by
 have hsum : u+v≠0 := by intro h; apply h2; linear_combination h
 have hp := Complex.normSq_pos.mpr hsum
 have hd := Complex.normSq_pos.mpr (sub_ne_zero.mpr h1)
 have hp' : Complex.normSq (u+v)<4 := by
   have he : Complex.normSq (u+v)+Complex.normSq (v-u)=4 := by
     have h₁:=sqnorm_one hu; have h₂:=sqnorm_one hv
     simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.add_im] at *
     nlinarith only [h₁,h₂]
   linarith
 let a := u/(u+v)
 have hr : a.re=1/2 := by
   dsimp [a]; rw [Complex.div_re]; field_simp; simp only [Complex.add_re,Complex.add_im,Complex.normSq_apply]
   have h₁:=sqnorm_one hu; have h₂:=sqnorm_one hv
   simp only [Complex.normSq_apply] at h₁ h₂
   nlinarith only [h₁,h₂]
 have hi : a.im^2=1/Complex.normSq (u+v)-1/4 := by
   have h : Complex.normSq a = 1/Complex.normSq (u+v) := by simp [a,Complex.normSq_div,sqnorm_one hu]
   rw [Complex.normSq_apply,hr] at h; linarith
 let e : ℝ := if 0≤a.im then 1 else -1
 have he : e^2=1 := by dsimp [e]; split <;> norm_num
 have h' : (⟨1/2,e*Real.sqrt (1/Complex.normSq (u+v)-1/4)⟩ : ℂ)=a := by
   apply Complex.ext; exact hr.symm
   change e*_ = _
   rw [← hi,Real.sqrt_sq_eq_abs]; dsimp [e]; split_ifs <;> simp_all [abs_of_nonneg,abs_of_neg]
 exact ⟨e,he,(by rw [arcArm,h']; dsimp [a]; field_simp),hp,hp'⟩

private lemma arm_continuousAt (e : ℝ) {w : ℂ} (hw : 0<Complex.normSq w) : ContinuousAt (arcArm e) w := by
 unfold arcArm
 have hh : ContinuousAt (fun z : ℂ => e*Real.sqrt (1/Complex.normSq z - 1/4)) w := by fun_prop (disch := positivity)
 exact continuousAt_id.mul (Complex.equivRealProdCLM.symm.continuous.continuousAt.comp (continuousAt_const.prodMk hh))

theorem closed_open_unit {A : Set ℂ} (hop : IsOpen A)
    (hf : ∀ p∈A, ∀ q∈A, ‖p-q‖≠1) {p q : ℂ} (hp : p∈closure A) (hq : q∈A) : ‖p-q‖≠1 := by
 intro he
 have heq : Continuous (fun z:ℂ => z - (p-q)) := by fun_prop
 have ht : ∀ᶠ z in 𝓝 p, z-(p-q)∈A := heq.continuousAt (hop.mem_nhds (by simpa using hq))
 obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hp _ ht
 exact hf z hz' _ hz (by simpa using he)

/-- Transversal passage from a regular arc of forbidden centres to an actual open gap. -/
theorem arc_sum_not_mem {A : Set ℂ} {x u v : ℂ} (ho : IsOpen A) (hf : ∀ p∈A, ∀ q∈A, ‖p-q‖≠1)
    (hu : ‖u‖=1) (hv : ‖v‖=1) (h1 : v≠u) (h2 : v≠-u)
    (harc : ∀ᶠ u' in 𝓝 u, ‖u'‖=1 → x+u'∈closure A) : x+u+v ∉ closure A := by
 obtain ⟨e,he,harm,hp,hp'⟩ := arms_at hu hv h1 h2
 have hc := arm_continuousAt e hp
 rw [ContinuousAt, harm] at hc
 have ht : ∀ᶠ w in 𝓝 (u+v), ‖arcArm e w‖=1 ∧ ‖w-arcArm e w‖=1 := by
   filter_upwards [continuousAt_const.eventually_lt (Complex.continuous_normSq.continuousAt (x := u+v)) hp,
        Complex.continuous_normSq.continuousAt.eventually_lt continuousAt_const hp'] with w h h'
   exact arm_norm he h h'
 have hs : ∀ᶠ w in 𝓝 (u+v), x+w ∉ A := by
   filter_upwards [hc harc,ht] with w h hh
   intro hmem
   exact closed_open_unit ho hf (h hh.1) hmem (by convert hh.2 using 1; rw [norm_sub_rev];congr 1; abel)
 have ht' : Tendsto (fun z : ℂ => z-x) (𝓝 (x+u+v)) (𝓝 (u+v)) := by
   have hc' : Continuous (fun z : ℂ => z-x) := by fun_prop
   simpa [ContinuousAt,add_assoc] using hc'.continuousAt (x := x+u+v)
 intro hh
 obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hh _ (ht' hs)
 exact hz (by simpa using hz')

end
end HN508.Tangent
