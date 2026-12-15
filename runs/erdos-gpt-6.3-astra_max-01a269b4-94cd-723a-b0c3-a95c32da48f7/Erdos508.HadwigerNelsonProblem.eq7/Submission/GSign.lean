import Submission.GDefs
import Submission.GLink

/-! # Correlation of sides of two tangents -/
namespace Erdos508.Geom.Cover
open Real Set Metric Topology Filter
noncomputable section

private lemma GSexp (t : ℝ) : u t = Complex.exp (↑(t*(π/3)) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  exact (Complex.re_add_im (u t)).symm

private lemma GSc : Continuous u := by
  simp_rw [funext GSexp]
  fun_prop

private lemma GSn (t : ℝ) : ‖u t‖ = 1 := by
  rw [GSexp, Complex.exp_mul_I, Complex.norm_cos_add_sin_mul_I]

private def GSpt (p : ℂ) (s e r : ℝ) := p + (r*e) • (Complex.I * u s)

private lemma GSct (p : ℂ) (s e : ℝ) : Continuous (GSpt p s e) := by
  unfold GSpt; fun_prop

private lemma GSsq (p : ℂ) (s e r x : ℝ) :
    dist (GSpt p s e r) (p + u x) ^ 2 = 1 + r*(r*e^2 + 2*(e*sn s x)) := by
  have sq (z : ℂ) : ‖z‖ ^ 2 = z.re*z.re + z.im*z.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have unit (t : ℝ) := (sq (u t)).symm.trans (by rw [GSn, one_pow] : ‖u t‖^2 = 1)
  rw [GSpt, dist_eq_norm_sub,add_sub_add_left_eq_sub,sq,sn,sub_mul,Real.sin_sub]
  have a := unit s
  have b := unit x
  simp [u] at a b ⊢
  linear_combination r^2*e^2*a + b

private lemma GSlt (p : ℂ) {s e x : ℝ} (h : e*sn s x < 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), dist (GSpt p s e r) (p + u x) < 1 := by
  have H : ∀ᶠ r in 𝓝 (0:ℝ), r*e^2 + 2*(e*sn s x) < 0 :=
    (show ContinuousAt (fun r : ℝ => r*e^2 + 2*(e*sn s x)) 0 by fun_prop).eventually
      (gt_mem_nhds (by linarith : 0*e^2 + 2*(e*sn s x) < 0))
  filter_upwards [H.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with r hr h0
  nlinarith [GSsq p s e r x, mul_neg_of_pos_of_neg (show 0 < r from h0) hr]

private lemma GSgt (p : ℂ) {s e x : ℝ} (h : 0 < e*sn s x) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), 1 < dist (GSpt p s e r) (p + u x) := by
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  change 0 < r at hr
  have a : 0 < r*(r*e^2 + 2*(e*sn s x)) := by positivity
  nlinarith [GSsq p s e r x,dist_nonneg (x := GSpt p s e r) (y := p + u x)]

private lemma GSsmall {r : ℝ} (hr : 0 < r) (h : r < 3) : 0 < sin (r*(π/3)) := by
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  nlinarith [Real.pi_pos]

variable (C : Cover)

-- A connected subset of one colour cannot straddle the circle about a point of that colour.
private lemma GScross {i : Hue} {A : Set ℂ} (conn : IsPreconnected A) (sub : A ⊆ C.Q i)
    {x y z : ℂ} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ C.Q i)
    (d : dist x z < 1) (e : 1 < dist y z) : False := by
  have D : ∀ᶠ w in 𝓝 z, dist x w < 1 :=
    (continuous_const.dist continuous_id).continuousAt.eventually (gt_mem_nhds d)
  have E : ∀ᶠ w in 𝓝 z, 1 < dist y w :=
    (continuous_const.dist continuous_id).continuousAt.eventually (lt_mem_nhds e)
  have m : z ∈ closure (interior (C.Q i)) := by rwa [← C.reg]
  obtain ⟨w,hw,hd,he⟩ := ((mem_closure_iff_frequently.mp m).and_eventually (D.and E)).exists
  have f : Continuous (fun v => dist v w) := by fun_prop
  obtain ⟨v,hv,q⟩ := conn.intermediate_value hx hy f.continuousOn (show (1:ℝ) ∈ _ from ⟨hd.le,he.le⟩)
  exact C.avoid i v w (sub hv) hw q

private lemma GSban {p : ℂ} {s e : ℝ} {i : Hue} (ne : e ≠ 0) (h : C.Live p s i) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), GSpt p s e r ∉ C.Q i := by
  obtain ⟨δ,hδ,H⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨w,hw,hw'⟩ := exists_between (lt_min hδ (by norm_num : (0:ℝ) < 3))
  have a : 0 < sn s (s-w) := by
    rw [sn,sub_sub_cancel]; exact GSsmall hw (lt_min_iff.mp hw').2
  have b : sn s (s+w) < 0 := by
    rw [sn, show s-(s+w) = -w by ring,neg_mul,Real.sin_neg]
    exact neg_neg_of_pos (GSsmall hw (lt_min_iff.mp hw').2)
  let A := (fun x => p + u x) '' ball s δ
  have co : IsPreconnected A := (convex_ball s δ).isPreconnected.image _
    (continuous_const.add GSc).continuousOn
  have sub : A ⊆ C.Q i := by rintro _ ⟨x,hx,rfl⟩; exact H hx
  have l : p + u (s-w) ∈ A := ⟨_, by simpa [Real.dist_eq,abs_of_pos hw] using (lt_min_iff.mp hw').1, rfl⟩
  have r : p + u (s+w) ∈ A := ⟨_, by simpa [Real.dist_eq,abs_of_pos hw] using (lt_min_iff.mp hw').1, rfl⟩
  rcases lt_or_gt_of_ne ne with n|n
  · filter_upwards [GSlt p (mul_neg_of_neg_of_pos n a),GSgt p (mul_pos_of_neg_of_neg n b)] with t lt gt ht
    exact C.GScross co sub l r ht (by rwa [dist_comm]) (by rwa [dist_comm])
  · filter_upwards [GSlt p (mul_neg_of_pos_of_neg n b),GSgt p (mul_pos n a)] with t lt gt ht
    exact C.GScross co sub r l ht (by rwa [dist_comm]) (by rwa [dist_comm])

private def GSray (p : ℂ) (s e : ℝ) (i : Hue) :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), GSpt p s e r ∈ C.Q i

-- Along a small ray only the locked pair remains. The locking condition prevents a switch.
private lemma GScolor {p : ℂ} {a b c d : Hue} (h : C.L p = {a,b,c,d})
    (lock : ¬ C.Strong {c,d} p) {s e : ℝ} (ne : e ≠ 0)
    (us : ∀ i ∈ ({a,b} : Set Hue), C.Live p s i) : ∃ i ∈ ({c,d} : Set Hue), C.GSray p s e i := by
  have T : Tendsto (GSpt p s e) (𝓝[>] 0) (𝓝 p) := by
    simpa [GSpt] using ((GSct p s e).continuousAt (x := 0)).continuousWithinAt
      (s := Ioi (0:ℝ)) |>.tendsto
  have B : ∀ᶠ r in 𝓝[>] (0:ℝ), C.L (GSpt p s e r) ⊆ {c,d} ∧ ¬ C.Strong {c,d} (GSpt p s e r) := by
    filter_upwards [T.eventually (C.upper p),T.eventually ((C.closedStrong _).isOpen_compl.mem_nhds lock),
      C.GSban ne (us a (by simp)), C.GSban ne (us b (by simp))] with r hr nr na nb
    refine ⟨?_,nr⟩
    intro i hi
    have j := hr hi
    rw [h] at j
    rcases j with rfl | rfl | j
    · exact (na hi).elim
    · exact (nb hi).elim
    · exact j
  obtain ⟨δ,hδ,H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp B
  let A := GSpt p s e '' Ioo 0 δ
  have conn : IsPreconnected A := isPreconnected_Ioo.image _ (GSct p s e).continuousOn
  have prop : ∀ z ∈ A, C.L z ⊆ {c,d} ∧ ¬ C.Strong {c,d} z := by
    rintro _ ⟨r,hr,rfl⟩; exact H hr
  have cov : A ⊆ C.Q c ∪ C.Q d := by
    intro z hz
    obtain ⟨i,hi⟩ := C.cover z
    rcases (show i = c ∨ i = d from (prop z hz).1 hi) with rfl|rfl
    · exact Or.inl hi
    · exact Or.inr hi
  have mono (i : Hue) (hi : A ⊆ C.Q i) : C.GSray p s e i :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨δ,hδ,fun r hr => hi ⟨r,hr,rfl⟩⟩
  by_cases kc : A ⊆ C.Q c
  · exact ⟨c,by simp,mono c kc⟩
  refine ⟨d,by simp,mono d ?_⟩
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp kc
  have xd := (cov hx).resolve_left nx
  intro y hy
  by_contra ny
  obtain ⟨z,hz,zc,zd⟩ := isPreconnected_closed_iff.mp conn _ _ (C.closed c) (C.closed d)
    cov ⟨y,hy,(cov hy).resolve_right ny⟩ ⟨x,hx,xd⟩
  obtain ⟨j,_,k,hk,rj,nk,st⟩ := C.linked z {c} c d zc zd rfl (fun eq => nx ((show d = c from eq) ▸ xd))
  obtain rfl : j = c := rj
  have eq : k = d := (show k = j ∨ k = d from (prop z hz).1 hk).resolve_left (fun e => nk e)
  subst k
  exact (prop z hz).2 st

private lemma GSsegment {p : ℂ} {i : Hue} (hi : i ∈ C.L p) {s e : ℝ} (ray : C.GSray p s e i) :
    ∃ A : Set ℂ, IsPreconnected A ∧ A ⊆ C.Q i ∧ p ∈ A ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), GSpt p s e r ∈ A := by
  obtain ⟨δ,hδ,H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ray
  have eq : GSpt p s e 0 = p := by simp [GSpt]
  refine ⟨GSpt p s e '' Ico 0 δ, isPreconnected_Ico.image _ (GSct p s e).continuousOn, ?_,
    ⟨0,⟨le_rfl,hδ⟩,eq⟩,mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨δ,hδ,?_⟩⟩
  · rintro _ ⟨r,⟨hr,hl⟩,rfl⟩
    rcases hr.eq_or_lt with rfl|hr
    · rw [eq]; exact hi
    · exact H ⟨hr,hl⟩
  · exact fun r hr => ⟨r,⟨hr.1.le,hr.2⟩,rfl⟩

-- Two equally coloured segments are connected through p, so they must approach
-- the unit circle about any point of that colour from the same side.
private lemma GSsame {p : ℂ} {i : Hue} (hi : i ∈ C.L p) {s t e f x : ℝ}
    (rs : C.GSray p s e i) (rt : C.GSray p t f i) (hx : i ∈ C.P p x) :
    0 ≤ (e * sn s x) * (f * sn t x) := by
  obtain ⟨A,hA,sA,pA,rA⟩ := C.GSsegment hi rs
  obtain ⟨B,hB,sB,pB,rB⟩ := C.GSsegment hi rt
  have conn := IsPreconnected.union p pA pB hA hB
  have sub := union_subset sA sB
  by_contra! neg
  rcases mul_neg_iff.mp neg with ⟨a,b⟩|⟨a,b⟩
  · obtain ⟨r,hr,er⟩ := (rA.and (GSgt p a)).exists
    obtain ⟨v,hv,ev⟩ := (rB.and (GSlt p b)).exists
    exact C.GScross conn sub (Or.inr hv) (Or.inl hr) hx ev er
  · obtain ⟨r,hr,er⟩ := (rA.and (GSlt p a)).exists
    obtain ⟨v,hv,ev⟩ := (rB.and (GSgt p b)).exists
    exact C.GScross conn sub (Or.inl hr) (Or.inr hv) hx er ev

-- The witness to failure of Strong persists on an arc. Move within the arc
-- to avoid the prescribed diameter.
private lemma GSwitness {p : ℂ} {c d : Hue} (lock : ¬ C.Strong {c,d} p) (s : ℝ) :
    ∃ x, sn s x ≠ 0 ∧ C.P p x ⊆ {c,d} := by
  unfold Strong at lock
  push Not at lock
  obtain ⟨z,dz,hz⟩ := lock
  obtain ⟨t,ht⟩ : ∃ t, p + u t = z := by
    have e := Complex.norm_mul_exp_arg_mul_I (z-p)
    have n : ‖z-p‖ = 1 := by rwa [dist_comm,dist_eq_norm_sub] at dz
    rw [n, Complex.ofReal_one, one_mul] at e
    exact ⟨(z-p).arg / (π/3), by rw [GSexp, div_mul_cancel₀ _ (by positivity), e, add_sub_cancel]⟩
  have cp : ContinuousAt (fun t => p + u t) t := (continuous_const.add GSc).continuousAt
  have B : ∀ᶠ x in 𝓝 t, C.P p x ⊆ {c,d} := by
    filter_upwards [cp.eventually (show ∀ᶠ w in 𝓝 (p + u t), C.L w ⊆ C.L z by rw [ht]; exact C.upper z)]
      with x hx
    exact hx.trans hz
  by_cases a : sn s t ≠ 0
  · exact ⟨t,a,B.self_of_nhds⟩
  have eq : sin ((s-t)*(π/3)) = 0 := not_not.mp a
  have cn : cos ((s-t)*(π/3)) ≠ 0 := by
    intro e
    have q := Real.sin_sq_add_cos_sq ((s-t)*(π/3))
    simp [eq,e] at q
  obtain ⟨δ,hδ,H⟩ := Metric.eventually_nhds_iff.mp B
  obtain ⟨w,hw,hw'⟩ := exists_between (lt_min hδ (by norm_num : (0:ℝ) < 3))
  refine ⟨t+w, ?_, H (by simpa [Real.dist_eq,abs_of_pos hw] using (lt_min_iff.mp hw').1)⟩
  rw [sn,← sub_sub,sub_mul,Real.sin_sub,eq,zero_mul,zero_sub]
  exact neg_ne_zero.mpr (mul_ne_zero cn (GSsmall hw (lt_min_iff.mp hw').2).ne')

private lemma GSorient {p : ℂ} {a b c d : Hue} (h : C.L p = {a,b,c,d})
    (lock : ¬ C.Strong {c,d} p) {s : ℝ}
    (us : ∀ i ∈ ({a,b} : Set Hue), C.Live p s i) :
    ∃ e : ℝ, e^2 = 1 ∧ C.GSray p s e c ∧ C.GSray p s (-e) d := by
  obtain ⟨i,hi,ri⟩ := C.GScolor h lock one_ne_zero us
  obtain ⟨j,hj,rj⟩ := C.GScolor h lock (neg_ne_zero.mpr one_ne_zero) us
  have ne : i ≠ j := by
    rintro rfl
    obtain ⟨x,nx,hx⟩ := C.GSwitness lock s
    have ci : c ∈ C.L p := by rw [h]; simp
    have di : d ∈ C.L p := by rw [h]; simp
    have dd : dist p (p + u x) = 1 := by simp [dist_eq_norm_sub,GSn]
    have ix : i ∈ C.P p x := by
      by_contra no
      rcases (show i = c ∨ i = d from hi) with rfl|rfl
      · exact C.singleton d di _ dd fun k hk => (show k = i ∨ k = d from hx hk).resolve_left
          (fun e => no (e ▸ hk))
      · exact C.singleton c ci _ dd fun k hk => (show k = c ∨ k = i from hx hk).resolve_right
          (fun e => no (e ▸ hk))
    have ip : i ∈ C.L p := by rw [h]; exact Or.inr (Or.inr hi)
    have H := C.GSsame ip ri rj ix
    nlinarith [sq_pos_of_ne_zero nx]
  rcases (show i = c ∨ i = d from hi) with rfl|rfl
  · have jd : j = d := (show j = i ∨ j = d from hj).resolve_left ne.symm
    subst j
    exact ⟨1,one_pow _,ri,rj⟩
  · have jc : j = c := (show j = c ∨ j = i from hj).resolve_right ne.symm
    subst j
    exact ⟨-1,by norm_num,rj,by rwa [neg_neg]⟩

theorem signs (C : Cover) {p : ℂ} {a b c d : Hue} (h : C.L p = {a,b,c,d})
    (n : ({a,b,c,d} : Set Hue).ncard = 4) (hard : C.Hard p) (lock : ¬ C.Strong {c,d} p)
    {s t x y : ℝ} (us : ∀ i ∈ ({a,b} : Set Hue), C.Live p s i)
    (ut : ∀ i ∈ ({a,b} : Set Hue), C.Live p t i) (vx : C.Meets p x {c,d}) (vy : C.Meets p y {c,d}) :
    0 ≤ sn s x * sn s y * sn t x * sn t y := by
  -- The lock supplies a common arc, so cardinality and hardness are not needed.
  clear n hard
  obtain ⟨e,he,ec,ed⟩ := C.GSorient h lock us
  obtain ⟨f,hf,fc,fd⟩ := C.GSorient h lock ut
  have corr (z : ℝ) (hz : C.Meets p z {c,d}) : 0 ≤ (e*sn s z)*(f*sn t z) := by
    obtain ⟨i,hi,iz⟩ := hz
    rcases (show i = c ∨ i = d from hi) with rfl|rfl
    · exact C.GSsame (by rw [h]; simp) ec fc iz
    · simpa only [neg_mul,mul_neg,neg_neg] using C.GSsame (by rw [h]; simp) ed fd iz
  have H := mul_nonneg (corr x vx) (corr y vy)
  rwa [show e*sn s x*(f*sn t x)*(e*sn s y*(f*sn t y)) =
      e^2*f^2*(sn s x * sn s y * sn t x * sn t y) by ring,he,hf,one_mul,one_mul] at H

end
end Erdos508.Geom.Cover
