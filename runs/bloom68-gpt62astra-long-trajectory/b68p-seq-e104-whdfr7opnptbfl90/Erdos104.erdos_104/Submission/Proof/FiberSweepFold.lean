import Submission.Proof.FiberSweepGates

/-! Ordinary vertical polar (not a charged seam). One vertical face of a
small box is empty; both horizontal faces are empty. Thus an increasing-u
strand cannot use such a box as a passage between outside labels. This is
a second derivative test on a LINE, not a surface Morse lemma. -/
namespace Research104.FiberSweep.Polar
noncomputable section
open MvPolynomial Set Filter
open scoped Classical Topology
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000

def slide (x : Point) (u : ℝ) := Function.update x 2 (x 2+u)

/-- Normalize the sign of the equation to make `F_vv>0` and choose `dir=±1`
to make `dir*F_u>0`. The width and heights can all be made arbitrarily small. -/
theorem fold_guard (F : P4) (x : Point) (dir : ℝ) (hz : eval x F=0) (hv : eval x (pderiv 3 F)=0)
    (hu : 0<dir*eval x (pderiv 2 F)) (hvv : 0<eval x (pderiv 3 (pderiv 3 F))) {ε : ℝ} (he : 0<ε) :
    ∃ a ∈ Ioo (-ε) 0, ∃ b ∈ Ioo 0 ε, ∃ c ∈ Ioo 0 ε, ∀ᶠ y in 𝓝 x,
      (∀ u ∈ Icc (-c) c, eval (shift (slide y (dir*u)) a) F≠0 ∧ eval (shift (slide y (dir*u)) b) F≠0) ∧
      (∀ v ∈ Icc a b, 0<eval (shift (slide y (dir*c)) v) F) ∧
      ∀ T : Finset ℝ, (∀ v ∈ T, v ∈ Icc a b ∧ eval (shift (slide y (dir*(-c))) v) F=0) → T.card≤2 := by
  let f (v : ℝ) := eval (shift x v) F
  have c₁ (P : P4) : Continuous (fun v => eval (shift x v) P) := P.continuous_eval.comp (by unfold shift; fun_prop)
  have der (P : P4) : deriv (fun v => eval (shift x v) P) = fun v => eval (shift x v) (pderiv 3 P) := by
    simp_rw [←profile_val x _ P]; funext v; rw [Polynomial.deriv,profile_der]
  have at0 (P : P4) : eval (shift x 0) P=eval x P := by simp [shift]
  have hmin : IsLocalMin f 0 := isLocalMin_of_deriv_deriv_pos (by dsimp only [f]; rw [der,der]; simpa only [at0] using hvv)
    (by dsimp only [f]; rw [der]; simpa only [at0] using hv) (c₁ F).continuousAt
  have near : ∀ᶠ v in 𝓝 (0:ℝ), 0 ≤ f v ∧ 0<dir*eval (shift x v) (pderiv 2 F) := by
    have hp := ((continuous_const.mul (c₁ (pderiv 2 F))).continuousAt (x := 0)).eventually_const_lt (by rwa [at0] : 0<dir*eval (shift x 0) (pderiv 2 F))
    filter_upwards [hmin,hp] with v h₁ h₂
    exact ⟨(show f 0=0 from (at0 _).trans hz) ▸ h₁,h₂⟩
  obtain ⟨ρ,hρ,zone⟩ := radius near
  obtain ⟨a,ha,b,hb,gate⟩ := event_gates F x (k := 2) hvv.ne' (lt_min he hρ)
  have V (v : Icc a b) := zone (a := v.val) (by simp only [sub_zero,zero_sub,zero_add]; exact ⟨(neg_le_neg (min_le_right ε ρ)).trans (ha.1.le.trans v.property.1),v.property.2.trans (hb.2.le.trans (min_le_right ..))⟩)
  let B (v u : ℝ) := shift (slide x (dir*u)) v
  have ct : Continuous (fun z : Icc a b × ℝ => B z.1 z.2) := by unfold B shift slide; fun_prop
  have uniform := uniform_pos (fun z : Icc a b × ℝ => dir*eval (B z.1 z.2) (pderiv 2 F))
    (continuous_const.mul ((pderiv 2 F).continuous_eval.comp ct)) (a := 0) (by simpa [B,slide] using fun v => (V v).2)
  have shifted : ∀ᶠ z : Point×ℝ in 𝓝 (x,0),
      (eval (shift (slide z.1 (dir*z.2)) a) F≠0 ∧ eval (shift (slide z.1 (dir*z.2)) b) F≠0 ∧
        ∀ T : Finset ℝ, (∀ r ∈ T, r ∈ Icc a b ∧ eval (shift (slide z.1 (dir*z.2)) r) F=0) → T.card≤2) := by
    have cs : Continuous (fun z : Point×ℝ => slide z.1 (dir*z.2)) := by unfold slide; fun_prop
    have lim : Tendsto (fun z : Point×ℝ => slide z.1 (dir*z.2)) (𝓝 (x,0)) (𝓝 x) := by
      have e : slide x (dir*0)=x := by simp [slide]
      have h : Tendsto _ (𝓝 (x,(0:ℝ))) (𝓝 (slide x (dir*0))) := cs.continuousAt
      rw [e] at h; exact h
    exact lim.eventually gate
  obtain ⟨U,hU,H,hH,box⟩ := mem_nhds_prod_iff.mp shifted
  obtain ⟨c₀,hc₀,size⟩ := radius (inter_mem uniform hH)
  let c := min c₀ (ε/2)
  have pc : 0<c := lt_min hc₀ (half_pos he)
  have hor {u : ℝ} (hint : u ∈ Icc (-c) c) := size (a := u) (by simp only [zero_sub,zero_add]; exact ⟨(neg_le_neg (min_le_left ..)).trans hint.1,hint.2.trans (min_le_left ..)⟩)
  have plus (v : Icc a b) : 0<eval (B v c) F := by
    have mono : StrictMonoOn (fun u => eval (B v u) F) (Icc (-c) c) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc ..) (F.continuous_eval.comp (by unfold B shift slide; fun_prop)).continuousOn
      intro u h; have zone' := (hor (interior_subset h)).1 v
      have d := PacketBlock.partial_deriv F (B v u) 2
      have upd (u t : ℝ) : Function.update (B v u) 2 (x 2+dir*t)=B v t := by
        funext i; fin_cases i <;> simp [B,slide,shift,Function.update,Fin.reduceFinMk]
      have eq : (B v u) 2=x 2+dir*u := by simp [B,slide,shift,Function.update,Fin.reduceFinMk]
      rw [eq] at d
      have dd' := d.comp u ((hasDerivAt_id u).const_mul dir |>.const_add (x 2))
      have dee : deriv (fun t => eval (B v t) F) u = eval (B v u) (pderiv 2 F)*dir := by
        simpa only [Function.comp_def,id_eq,mul_one,upd] using dd'.deriv
      change 0 < deriv (fun t => eval (B v t) F) u
      rw [dee,mul_comm]; exact zone'
    have lo := (V v).1
    have z : eval (B v 0) F=f v := by simp [B,slide,f]
    exact lt_of_le_of_lt lo (z ▸ mono ⟨by linarith,pc.le⟩ ⟨by linarith,le_rfl⟩ pc)
  have st : Continuous (fun z : Icc a b × Point => shift (slide z.2 (dir*c)) z.1) := by unfold shift slide; fun_prop
  have stable := uniform_pos _ (F.continuous_eval.comp st) plus
  refine ⟨a,⟨(neg_le_neg (min_le_left ..)).trans_lt ha.1,ha.2⟩,b,⟨hb.1,hb.2.trans_le (min_le_left ..)⟩,
    c,⟨pc,(min_le_right ..).trans_lt (half_lt_self he)⟩,?_⟩
  filter_upwards [hU,stable] with y hy stay
  exact ⟨fun u hint => ⟨(@box (y,u) ⟨hy,(hor hint).2⟩).1,(@box (y,u) ⟨hy,(hor hint).2⟩).2.1⟩,
    fun v hv' => stay ⟨v,hv'⟩,(@box (y,-c) ⟨hy,(hor ⟨le_rfl,by linarith⟩).2⟩).2.2⟩

end
end Research104.FiberSweep.Polar
