import Submission.Sel.SeamTransfer

/-! Middle-seam interface for the subsequent one-dimensional dynamics. All
functions are real phase offsets; values outside the indicated germs do not
matter. The signs `arc s true/false` are the open sets `s.pos/s.neg`. -/
namespace HNSel.Seam
open Sharp Set Filter Metric
open scoped Topology ContDiff
noncomputable section

def invP2 : ℝ → ℝ := (mark_deriv 1).localInverse p2 (velocity 1) 0 velocity_sign.2.1.ne'

theorem inv_zero : invP2 0 = 0 := by
  calc invP2 0 = invP2 (p2 0) := congrArg invP2 (mark_zero 1).symm
       _ = 0 := ((mark_deriv 1).hasStrictFDerivAt_equiv velocity_sign.2.1.ne').localInverse_apply_image

theorem inv_right : ∀ᶠ u in 𝓝 (0:ℝ), p2 (invP2 u)=u := by
  rw [← mark_zero 1]; exact (mark_deriv 1).eventually_right_inverse _

theorem inv_analytic : AnalyticAt ℝ invP2 0 := by
  apply ContDiffAt.analyticAt
  rw [← mark_zero 1]
  exact ((mark_analytic 1).contDiffAt (n := ω)).to_localInverse ((mark_deriv 1).hasStrictFDerivAt_equiv velocity_sign.2.1.ne').hasFDerivAt (by norm_num)

theorem inv_smooth : ContDiffAt ℝ 2 invP2 0 := inv_analytic.contDiffAt

theorem inv_deriv : HasStrictDerivAt invP2 (velocity 1)⁻¹ 0 := by
  rw [← mark_zero 1]; exact (mark_deriv 1).to_localInverse _

def J : ℝ → ℝ := p1 ∘ invP2
def G : ℝ → ℝ := p3 ∘ invP2

theorem J_zero : J 0 = 0 := by simp only [J,Function.comp_apply,inv_zero,mark_zero,p1]
theorem G_zero : G 0 = 0 := by simp only [G,Function.comp_apply,inv_zero,mark_zero,p3]
theorem J_analytic : AnalyticAt ℝ J 0 := (inv_zero ▸ mark_analytic 0).comp inv_analytic
theorem G_analytic : AnalyticAt ℝ G 0 := (inv_zero ▸ mark_analytic 2).comp inv_analytic
theorem J_smooth : ContDiffAt ℝ 2 J 0 := (inv_zero ▸ mark_smooth 0).comp 0 inv_smooth
theorem G_smooth : ContDiffAt ℝ 2 G 0 := (inv_zero ▸ mark_smooth 2).comp 0 inv_smooth

theorem J_deriv : HasStrictDerivAt J (-(16/11)) 0 := by
  apply (((show HasStrictDerivAt p1 (velocity 0) (invP2 0) by rw [inv_zero]; exact mark_deriv 0)).comp 0 inv_deriv).congr_deriv
  change velocity 0 / velocity 1 = _
  rw [velocity_eq,velocity_eq]; change ((11-5*root33)/22)/(2*root33/(15+root33))= _
  have hp := root33_bounds.1
  field_simp; nlinarith [root33_sq]

def dilation : ℝ := (11+37*Real.sqrt 33)/176

theorem G_deriv : HasStrictDerivAt G dilation 0 := by
  apply (((show HasStrictDerivAt p3 (velocity 2) (invP2 0) by rw [inv_zero]; exact mark_deriv 2)).comp 0 inv_deriv).congr_deriv
  change velocity 2 / velocity 1 = _
  rw [velocity_eq,velocity_eq]; unfold dilation; rw [← root33_eq]
  change ((root33-1)/(root33+1))/(2*root33/(15+root33))= _
  have hp := root33_bounds.1
  field_simp; nlinarith [root33_sq,show root33^3=root33*33 by rw [pow_succ,root33_sq]; ring]

theorem dilation_gt_one : 1 < dilation := by
  unfold dilation; rw [← root33_eq]; linarith [root33_bounds.1]

/-- The open implication (3), uniform in the *moving* center and in the input
offset from it. The two shifts at `x` are in the same open sign `b`. -/
theorem moving_rule {s : Pure} {x : ℝ} {b : Bool} {col : ℂ → Fin 3}
    (h₁ : x+sharpKappa ∈ arc s b) (h₂ : x+2*sharpKappa ∈ arc s b) (hc : ProperThree s.mask col) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (x,0), p.1 ∈ s.border → p.1+p.2 ∈ arc s (!b) →
      p.1+J p.2 ∈ arc s b → p.1+G p.2 ∈ arc s (!b) := by
  have Ti : Tendsto invP2 (𝓝 0) (𝓝 0) := by simpa only [inv_zero] using inv_smooth.continuousAt.tendsto
  have T : Tendsto (fun p : ℝ × ℝ => (p.1,invP2 p.2)) (𝓝 (x,0)) (𝓝 (x,0)) :=
    (continuous_fst.tendsto (x,(0:ℝ))).prodMk_nhds (Ti.comp (continuous_snd.tendsto (x,(0:ℝ))))
  filter_upwards [T.eventually (pure_transfer h₁ h₂ hc),(continuous_snd.tendsto (x,(0:ℝ))).eventually inv_right] with p h hi hy hu hJ
  exact h hy hJ (by rw [hi]; exact hu)

/-- Patch/radius version for direct use by the local expanding dynamics. The
only geometric hypotheses are mixedness at `x` and the two pure translates. -/
theorem local_transfer (s : Pure) (x : ℝ) (hx : x ∈ s.border)
    (h₁ : x+sharpKappa ∉ s.border) (h₂ : x+2*sharpKappa ∉ s.border)
    {col : ℂ → Fin 3} (hc : ProperThree s.mask col) :
    ∃ (b : Bool) (δ : ℝ), 0<δ ∧ x+sharpKappa ∈ arc s b ∧ x+2*sharpKappa ∈ arc s b ∧
      ∀ y u : ℝ, |y-x|<δ → |u-y|<δ → y ∈ s.border → u ∈ arc s (!b) →
        y+J (u-y) ∈ arc s b → y+G (u-y) ∈ arc s (!b) := by
  obtain ⟨d,hd⟩ := pure_of_good h₁
  obtain ⟨b,hb⟩ := pure_of_good h₂
  have he : d=b := by
    by_contra hn; have he : d= !b := by cases d <;> cases b <;> simp_all
    exact opposite hx (he ▸ hd) hb col hc
  subst d
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff_ball.mp (moving_rule hd hb hc)
  refine ⟨b,δ,hδ,hd,hb,?_⟩
  intro y u hy hu hm ha hj
  have hmem : (y,u-y) ∈ ball (x,(0:ℝ)) δ := by rw [← ball_prod_same]; simpa [Real.dist_eq] using And.intro hy hu
  exact hh _ hmem hm (by simpa using ha) hj

end
end HNSel.Seam
