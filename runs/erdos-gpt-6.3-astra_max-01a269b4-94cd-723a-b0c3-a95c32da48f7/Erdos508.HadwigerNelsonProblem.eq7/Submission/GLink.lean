import Submission.GCore

/-! # Lock axes and connectivity of regular covers -/
namespace Erdos508.Geom.Cover
open Set Filter Metric Topology

private lemma GLsq (z : ℂ) : ‖z‖ ^ 2 = z.re*z.re + z.im*z.im := by
  rw [Complex.sq_norm, Complex.normSq_apply]

-- Local right inverse of the difference of two unit vectors, away from tangencies.
private lemma GLbranch {z v : ℂ} (hz : z ≠ 0) (hv : ‖v‖ = 1) (hu : ‖v+z‖ = 1)
    (hn : v+z ≠ -v) : ∃ f : ℂ → ℂ, ContinuousAt f z ∧ f z = v ∧
    ∀ᶠ t in 𝓝 z, ‖f t‖ = 1 ∧ ‖f t+t‖ = 1 := by
  let w := v / z
  have p : w*z = v := div_mul_cancel₀ _ hz
  have q : (w+1)*z = v+z := by rw [add_mul,one_mul,p]
  have l : ‖w+1‖ = ‖w‖ := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hz)
    rw [← norm_mul,← norm_mul,p,q,hv,hu]
  have e : w.re = -1/2 := by
    have h := congrArg (fun r : ℝ => r^2) l
    simp only [GLsq, Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,add_zero] at h
    linarith
  have nn : w.im ≠ 0 := by
    intro h
    have a : w+1 = -w := by apply Complex.ext <;> simp [e,h]; norm_num
    exact hn (by rw [← q,a,neg_mul,p])
  let D (t : ℂ) := 1 / ‖t‖^2 - 1/4
  have b : D z = w.im ^ 2 := by
    have h : ‖w‖ ^ 2 = 1 / ‖z‖ ^ 2 := by simp [w,hv]
    rw [GLsq,e] at h
    unfold D
    linarith
  obtain ⟨a,ha,he⟩ : ∃ a : ℝ, a^2 = 1 ∧ a*Real.sqrt (D z) = w.im := by
    rw [b,Real.sqrt_sq_eq_abs]
    rcases lt_or_gt_of_ne nn with h|h
    · exact ⟨-1,by norm_num,by rw [abs_of_neg h];ring⟩
    · exact ⟨1,by norm_num,by rw [abs_of_pos h,one_mul]⟩
  let g (t : ℂ) := ((↑(-1/2:ℝ) : ℂ) + ↑(a * Real.sqrt (D t)) * Complex.I)
  have nz : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
  have dc : ContinuousAt D z := by unfold D; fun_prop (disch := assumption)
  refine ⟨fun t => g t * t, by unfold g; fun_prop, ?_, ?_⟩
  · change g z * z = v
    rw [show g z = w by apply Complex.ext <;> simp [g,e,he], p]
  filter_upwards [dc.eventually (lt_mem_nhds (show 0 < D z by rw [b]; exact sq_pos_of_ne_zero nn)),
    eventually_ne_nhds hz] with t ht nt
  have eq : (a * Real.sqrt (D t))^2 = D t := by rw [mul_pow,ha,one_mul,Real.sq_sqrt ht.le]
  have E (u : ℂ) (h : ‖u‖^2 = 1/‖t‖^2) : ‖u*t‖ = 1 := by
    have e' : ‖u*t‖^2 = 1 := by
      rw [norm_mul,mul_pow,h,div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr nt))]
    nlinarith [norm_nonneg (u*t)]
  rw [show g t * t + t = (g t + 1) * t by ring]
  constructor <;> apply E <;> rw [GLsq] <;>
    simp [g,D] <;> simp [D] at eq <;> linarith

lemma GLmeet {p x y : ℂ} (h : dist p x = 1) (k : dist p y = 1)
    (ne : x ≠ y) (na : x+y ≠ p+p) {U : Set ℂ} (ho : U ∈ 𝓝 p) :
    ∀ᶠ t : ℂ × ℂ in 𝓝 (x,y), ∃ z ∈ U, dist z t.1 = 1 ∧ dist z t.2 = 1 := by
  rw [dist_eq_norm_sub] at h k
  obtain ⟨f,c,e,F⟩ := GLbranch (sub_ne_zero.mpr ne) h
    (by simpa only [sub_add_sub_cancel] using k)
    (fun a => na (by linear_combination (norm := ring) -a))
  have ct : ContinuousAt (fun t : ℂ × ℂ => t.1-t.2) (x,y) := by fun_prop
  have cs : ContinuousAt (fun t : ℂ × ℂ => f (t.1-t.2)+t.1) (x,y) :=
    (c.comp (f := fun t : ℂ × ℂ => t.1-t.2) ct).add continuousAt_fst
  have u : ∀ᶠ t : ℂ × ℂ in 𝓝 (x,y), f (t.1-t.2)+t.1 ∈ U :=
    cs.eventually (show ∀ᶠ w in 𝓝 (f (x-y)+x), w ∈ U by simpa [e] using ho)
  filter_upwards [u,ct.eventually F] with t H J
  refine ⟨_,H,by simpa [dist_eq_norm_sub] using J.1,?_⟩
  rw [dist_eq_norm_sub,add_sub_assoc]
  exact J.2

private lemma GLperp {u t : ℂ} (hu : ‖u‖ = 1) (h : ‖t‖ < 2)
    (d : t.re*u.re+t.im*u.im = 0) :
    ‖Real.sqrt (1-‖t‖^2/4) • u + t/2‖ = 1 := by
  let r := Real.sqrt (1-‖t‖^2/4)
  have hr : r^2 = 1-‖t‖^2/4 := Real.sq_sqrt (by nlinarith [norm_nonneg t])
  have eq : ‖r • u + t/2‖^2 = 1 := by
    have hu' : u.re*u.re+u.im*u.im = 1 := by rw [← GLsq,hu,one_pow]
    rw [GLsq] at hr ⊢
    simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,
      Complex.div_ofNat_re,Complex.div_ofNat_im]
    linear_combination r^2 * hu' + hr + r*d
  change ‖r • u + t/2‖ = 1
  nlinarith [norm_nonneg (r • u + t/2)]

variable (C : Cover)

/-- A lock separates unlike colours along every nearby line perpendicular to its axis. -/
theorem block {a b : Hue} {p w : ℂ} (hp : a ∈ C.L p) (hq : b ∈ C.L p)
    (d : dist p w = 1) (s : C.L w ⊆ {a,b}) :
    ∃ δ > 0, ∀ x y : ℂ, x ∈ C.Q a → y ∈ C.Q b → dist x p < δ → dist y p < δ →
      (x-y).re*(w-p).re + (x-y).im*(w-p).im = 0 → x=y := by
  let u := w-p
  have hu : ‖u‖ = 1 := by rwa [dist_comm,dist_eq_norm_sub] at d
  let f (t : ℂ × ℂ) := Real.sqrt (1-‖t.1-t.2‖^2/4) • u + (t.1+t.2)/2
  have cf : Continuous f := by unfold f; fun_prop
  have ef : f (p,p) = w := by simp [f,u]
  let V := interior {z | C.L z ⊆ C.L w}
  have vw : w ∈ V := mem_interior_iff_mem_nhds.mpr (C.upper w)
  have ne : p+p ≠ f (p,p)+f (p,p) := by
    rw [ef]
    intro e
    have : p = w := by linear_combination e/2
    simp [this] at d
  have good : ∀ᶠ t : ℂ × ℂ in 𝓝 (p,p),
      f t ∈ V ∧ t.1+t.2 ≠ f t+f t ∧ ‖t.1-t.2‖ < 2 := by
    filter_upwards [(isOpen_interior.preimage cf).mem_nhds (show f (p,p) ∈ V by rwa [ef]),
      (isOpen_ne_fun (continuous_fst.add continuous_snd) (cf.add cf)).mem_nhds ne,
      (isOpen_lt (continuous_fst.sub continuous_snd).norm continuous_const).mem_nhds
          (show ‖(p,p).1-(p,p).2‖ < 2 by simp)] with t h j l
    exact ⟨h,j,l⟩
  obtain ⟨δ,hδ,H⟩ := Metric.eventually_nhds_iff.mp good
  refine ⟨δ,hδ,?_⟩
  intro x y hx hy dx dy h
  by_contra n
  obtain ⟨hv,hn,hl⟩ := H (y := (x,y)) (max_lt dx dy)
  have h1 : dist (f (x,y)) x = 1 := by
    rw [dist_eq_norm_sub,show f (x,y)-x = Real.sqrt (1-‖y-x‖^2/4) • u + (y-x)/2 by
      unfold f;dsimp;rw [norm_sub_rev y];ring]
    exact GLperp hu (by rwa [norm_sub_rev]) (by rw [← neg_sub x,Complex.neg_re,Complex.neg_im];linarith)
  have h2 : dist (f (x,y)) y = 1 := by
    rw [dist_eq_norm_sub,show f (x,y)-y = Real.sqrt (1-‖x-y‖^2/4) • u + (x-y)/2 by
      unfold f;dsimp;ring]
    exact GLperp hu hl h
  have hcl : (x,y) ∈ closure (interior (C.Q a) ×ˢ interior (C.Q b)) := by
    rw [closure_prod_eq,← C.reg,← C.reg]; exact ⟨hx, hy⟩
  obtain ⟨t,⟨ha,hb⟩,z,hz,e,g⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually
    (GLmeet h1 h2 n hn (isOpen_interior.mem_nhds hv))).exists
  obtain ⟨i,hi⟩ := C.cover z
  have sub : C.L z ⊆ C.L w := interior_subset hz
  rcases (show i = a ∨ i = b from s (sub hi)) with rfl|rfl
  · exact C.avoid i z _ hi ha e
  · exact C.avoid i z _ hi hb g

private noncomputable def GLcoord (u z : ℂ) : ℝ := z.re*u.re + z.im*u.im

private lemma GLshift {u : ℂ} (hu : u ≠ 0) {x : ℂ} {V : Set ℂ} (hv : V ∈ 𝓝 x) :
    ∃ y ∈ V, y ≠ x ∧ GLcoord u y = GLcoord u x := by
  have c : ContinuousAt (fun r : ℝ => x + r • (u*Complex.I)) 0 := by fun_prop
  have e : ∀ᶠ r : ℝ in 𝓝 0, x + r • (u*Complex.I) ∈ V := c.eventually
    (show ∀ᶠ y in 𝓝 (x + (0:ℝ) • (u*Complex.I)), y ∈ V by simpa using hv)
  obtain ⟨t,ht,nt⟩ := ((e.filter_mono (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))).and
    eventually_mem_nhdsWithin).exists
  refine ⟨_,ht,?_,?_⟩
  · exact fun h => smul_ne_zero (show t ≠ 0 from nt) (mul_ne_zero hu Complex.I_ne_zero)
      (add_left_cancel (h.trans (add_zero x).symm))
  · simp [GLcoord]; ring

private lemma GLtrans {u f x : ℂ} (e : GLcoord u x = GLcoord u f)
    (V : Set ℂ) (h : V ∈ 𝓝 x) :
    ∀ᶠ t in 𝓝 f, ∃ z ∈ V, GLcoord u z = GLcoord u t := by
  have c : ContinuousAt (fun t : ℂ => x-f+t) f := by fun_prop
  have F := c.eventually (show ∀ᶠ t in 𝓝 (x-f+f), t ∈ V by simpa using h)
  filter_upwards [F] with t ht
  refine ⟨_,ht,?_⟩
  simp only [GLcoord,Complex.add_re,Complex.sub_re,Complex.add_im,Complex.sub_im] at *
  linarith

private lemma GLslice {u p : ℂ} {r : ℝ} {a b : Hue} {A B : Set ℂ}
    (ha : IsOpen A) (hb : IsOpen B) (hdis : Disjoint A B)
    (hcov : ball p r \ (C.Q a ∩ C.Q b) ⊆ A ∪ B)
    {t : ℂ} (xa : ∃ z ∈ ball p r ∩ A, GLcoord u z = GLcoord u t)
    (yb : ∃ z ∈ ball p r ∩ B, GLcoord u z = GLcoord u t) :
    ∃ z ∈ ball p r ∩ (C.Q a ∩ C.Q b), GLcoord u z = GLcoord u t := by
  let S := {z | GLcoord u z = GLcoord u t}
  have hc : Convex ℝ S := by
    intro x hx y hy α β _ _ e
    simp only [S,mem_ofPred_eq,GLcoord,Complex.add_re,Complex.add_im,Complex.smul_re,
      Complex.smul_im,smul_eq_mul] at hx hy ⊢
    linear_combination α*hx + β*hy + (t.re*u.re+t.im*u.im)*e
  obtain ⟨x,⟨hx,hx'⟩,ex⟩ := xa
  obtain ⟨y,⟨hy,hy'⟩,ey⟩ := yb
  by_contra! H
  have sub : ball p r ∩ S ⊆ A ∪ B := fun z hz =>
    hcov ⟨hz.1, fun hf => H z ⟨hz.1,hf⟩ hz.2⟩
  obtain ⟨z,_,h₁,h₂⟩ := ((convex_ball p r).inter hc).isPreconnected A B ha hb sub
    ⟨x,⟨hx,ex⟩,hx'⟩ ⟨y,⟨hy,ey⟩,hy'⟩
  exact disjoint_left.mp hdis h₁ h₂

private lemma GLapart {u p : ℂ} {r : ℝ} {a b : Hue} {A B : Set ℂ} (hu : u ≠ 0)
    (ban : ∀ x ∈ ball p r, ∀ y ∈ ball p r, x ∈ C.Q a → y ∈ C.Q b →
      GLcoord u x = GLcoord u y → x = y)
    (ha : IsOpen A) (hb : IsOpen B) (hdis : Disjoint A B)
    (hcov : ball p r \ (C.Q a ∩ C.Q b) ⊆ A ∪ B)
    {x y : ℂ} (hx : x ∈ ball p r ∩ A) (hy : y ∈ ball p r ∩ B) :
    GLcoord u x ≠ GLcoord u y := by
  intro e
  obtain ⟨f,⟨hf,hfa,_⟩,ef⟩ := C.GLslice ha hb hdis hcov ⟨x,hx,e⟩ ⟨y,hy,rfl⟩
  have hcl : f ∈ closure (interior (C.Q a)) := by rwa [← C.reg]
  obtain ⟨t,ta,ht,xa,yb⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually
    ((isOpen_ball.eventually_mem hf).and
      ((GLtrans (e.trans ef.symm) _ ((isOpen_ball.inter ha).mem_nhds hx)).and
        (GLtrans ef.symm _ ((isOpen_ball.inter hb).mem_nhds hy))))).exists
  obtain ⟨z,⟨hz,_,hzb⟩,ez⟩ := C.GLslice ha hb hdis hcov xa yb
  obtain ⟨v,⟨hv,hva⟩,n,ev⟩ := GLshift hu ((isOpen_ball.inter isOpen_interior).mem_nhds
    (show t ∈ ball p r ∩ interior (C.Q a) from ⟨ht,ta⟩))
  exact n ((ban v hv z hz (interior_subset hva) hzb (ev.trans ez.symm)).trans
    (ban t ht z hz (interior_subset ta) hzb ez.symm).symm)

private lemma GLlocal {a b : Hue} {U : Set ℂ} (ho : IsOpen U) {p : ℂ} (hp : p ∈ U)
    (hf : p ∈ C.Q a ∩ C.Q b) (h : ¬ C.Strong {a,b} p) :
    ∃ u : ℂ, u ≠ 0 ∧ ∃ r > 0, ball p r ⊆ U ∧
      ∀ x ∈ ball p r, ∀ y ∈ ball p r, x ∈ C.Q a → y ∈ C.Q b →
        GLcoord u x = GLcoord u y → x = y := by
  unfold Strong at h
  push Not at h
  obtain ⟨w,d,s⟩ := h
  obtain ⟨δ,hδ,H⟩ := C.block hf.1 hf.2 d s
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hp)
  refine ⟨w-p, sub_ne_zero.mpr (fun e => by simp [e] at d), min δ r, lt_min hδ hr,
    (ball_subset_ball (min_le_right _ _)).trans sub, ?_⟩
  intro x hx y hy xa yb e
  apply H x y xa yb (lt_min_iff.mp hx).1 (lt_min_iff.mp hy).1
  simp only [GLcoord,Complex.sub_re,Complex.sub_im] at e ⊢
  linarith

/-- Removing one unlocked contact locus preserves both connectivity and density. -/
lemma GLremove {a b : Hue} {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    (h : ∀ p ∈ U, p ∈ C.Q a ∩ C.Q b → ¬ C.Strong {a,b} p) :
    IsPreconnected (U \ (C.Q a ∩ C.Q b)) ∧ U ⊆ closure (U \ (C.Q a ∩ C.Q b)) := by
  let V := U \ (C.Q a ∩ C.Q b)
  have vo : IsOpen V := ho.sdiff ((C.closed a).inter (C.closed b))
  have dense : U ⊆ closure V := by
    intro p hp
    by_cases hf : p ∈ C.Q a ∩ C.Q b
    · obtain ⟨u,hu,r,hr,sub,ban⟩ := C.GLlocal ho hp hf (h p hp hf)
      apply mem_closure_iff_nhds.mpr
      intro W hw
      obtain ⟨z,⟨hz,hz'⟩,n,e⟩ := GLshift hu (inter_mem hw (ball_mem_nhds p hr))
      exact ⟨z,hz,sub hz',fun k => n (ban _ hz' _ (mem_ball_self hr) k.1 hf.2 e)⟩
    · exact subset_closure ⟨hp,hf⟩
  refine ⟨?_,dense⟩
  intro R S ro so cov R₀ S₀
  by_contra n
  let A := V ∩ R
  let B := V ∩ S
  have ha : IsOpen A := vo.inter ro
  have hb : IsOpen B := vo.inter so
  have dis : Disjoint A B := disjoint_left.mpr fun z hz hz' => n ⟨z,hz.1,hz.2,hz'.2⟩
  have sub : V ⊆ A ∪ B := fun z hz => (cov hz).imp (fun k => ⟨hz,k⟩) (fun k => ⟨hz,k⟩)
  have us : U ⊆ closure A ∪ closure B := by
    rw [← closure_union]; exact dense.trans (closure_mono sub)
  obtain ⟨x,xr⟩ := R₀
  obtain ⟨y,ys⟩ := S₀
  obtain ⟨p,hp,pa,pb⟩ := isPreconnected_closed_iff.mp hc _ _ isClosed_closure
    isClosed_closure us ⟨x,xr.1.1,subset_closure xr⟩ ⟨y,ys.1.1,subset_closure ys⟩
  have hf : p ∈ C.Q a ∩ C.Q b := by
    by_contra np
    rcases sub (show p ∈ V from ⟨hp,np⟩) with j|j
    · exact disjoint_left.mp (dis.closure_right ha) j pb
    · exact disjoint_left.mp (dis.symm.closure_right hb) j pa
  obtain ⟨u,hu,r,hr,ru,ban⟩ := C.GLlocal ho hp hf (h p hp hf)
  have hcov : ball p r \ (C.Q a ∩ C.Q b) ⊆ A ∪ B := fun z hz => sub ⟨ru hz.1,hz.2⟩
  obtain ⟨z,hz,nz,e⟩ := GLshift hu (ball_mem_nhds p hr)
  rcases hcov ⟨hz, fun k => nz (ban z hz p (mem_ball_self hr) k.1 hf.2 e)⟩ with za|zb
  · obtain ⟨t,tb,ht,x',hx,et⟩ := ((mem_closure_iff_frequently.mp pb).and_eventually
      ((isOpen_ball.eventually_mem (mem_ball_self hr)).and (GLtrans e (ball p r ∩ A)
        ((isOpen_ball.inter ha).mem_nhds ⟨hz,za⟩)))).exists
    exact C.GLapart hu ban ha hb dis hcov hx ⟨ht,tb⟩ et
  · obtain ⟨t,ta,ht,y',hy,et⟩ := ((mem_closure_iff_frequently.mp pa).and_eventually
      ((isOpen_ball.eventually_mem (mem_ball_self hr)).and (GLtrans e (ball p r ∩ B)
        ((isOpen_ball.inter hb).mem_nhds ⟨hz,zb⟩)))).exists
    exact C.GLapart hu ban ha hb dis hcov ⟨ht,ta⟩ hy et.symm

private lemma GLmany (S : Set (Hue × Hue)) {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    (h : ∀ p ∈ U, ∀ k ∈ S, p ∈ C.Q k.1 ∩ C.Q k.2 → ¬ C.Strong {k.1,k.2} p) :
    ∃ V ⊆ U, IsPreconnected V ∧ U ⊆ closure V ∧
      ∀ p ∈ V, ∀ k ∈ S, p ∉ C.Q k.1 ∩ C.Q k.2 := by
  induction S, S.toFinite using Set.Finite.induction_on generalizing U with
  | empty => exact ⟨U,Subset.rfl,hc,subset_closure,by simp⟩
  | @insert k S _ _ ih =>
    obtain ⟨conn,den⟩ := C.GLremove ho hc (fun p hp => h p hp k (mem_insert _ _))
    obtain ⟨V,sub,vco,dv,hv⟩ := ih (ho.sdiff ((C.closed _).inter (C.closed _))) conn
      (fun p hp l hl => h p hp.1 l (mem_insert_of_mem _ hl))
    refine ⟨V,sub.trans sdiff_subset,vco,den.trans (closure_minimal dv isClosed_closure),?_⟩
    intro p hp l hl
    rcases hl with rfl|hl
    · exact (sub hp).2
    · exact hv p hp l hl

private lemma GLhit {V U : Set ℂ} (ho : IsOpen U) (h : U ⊆ closure V)
    {p : ℂ} (hp : p ∈ U) {T : Set Hue} {i : Hue} (hi : i ∈ C.L p) (ht : i ∈ T) :
    (V ∩ ⋃ j : T, C.Q j).Nonempty := by
  have hcl : p ∈ closure (interior (C.Q i)) := by rw [← C.reg]; exact hi
  obtain ⟨x,hx,xi⟩ := mem_closure_iff_nhds.mp hcl _ (ho.mem_nhds hp)
  obtain ⟨z,zi,hz⟩ := mem_closure_iff_nhds.mp (h hx) _ (isOpen_interior.mem_nhds xi)
  exact ⟨z,hz,mem_iUnion.mpr ⟨⟨i,ht⟩,interior_subset zi⟩⟩

/-- The graph of strong pairs is connected on each palette. -/
theorem linked : C.Linked := by
  intro p T i j hi hj it jt
  by_contra n
  let S := {k : Hue × Hue | k.1 ∈ T ∧ k.2 ∉ T}
  have H : ∀ᶠ y in 𝓝 p, ∀ k : Hue × Hue, k ∈ S → y ∈ C.Q k.1 ∩ C.Q k.2 →
      ¬ C.Strong {k.1,k.2} y := by
    apply eventually_all.mpr
    intro k
    by_cases h : C.Strong {k.1,k.2} p
    · filter_upwards [C.upper p] with z hz ht hf
      exact False.elim (n ⟨k.1,hz hf.1,k.2,hz hf.2,ht.1,ht.2,h⟩)
    · filter_upwards [(C.closedStrong _).isOpen_compl.mem_nhds h] with z hz _ _
      exact hz
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp H
  obtain ⟨V,_,hc,dv,hv⟩ := C.GLmany S isOpen_ball (convex_ball p r).isPreconnected
    (fun _ hy => h hy)
  have cov : V ⊆ (⋃ k : T, C.Q k) ∪ (⋃ k : ↥(Tᶜ : Set Hue), C.Q k) := by
    intro z _
    obtain ⟨k,hk⟩ := C.cover z
    by_cases hk' : k ∈ T
    · exact Or.inl (mem_iUnion.mpr ⟨⟨k,hk'⟩,hk⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k,hk'⟩,hk⟩)
  obtain ⟨z,hz,ha,hb⟩ := isPreconnected_closed_iff.mp hc _ _
    (isClosed_iUnion_of_finite (fun _ => C.closed _)) (isClosed_iUnion_of_finite (fun _ => C.closed _))
    cov (C.GLhit isOpen_ball dv (mem_ball_self hr) hi it)
    (C.GLhit isOpen_ball dv (mem_ball_self hr) hj jt)
  obtain ⟨a,ha⟩ := mem_iUnion.mp ha
  obtain ⟨b,hb⟩ := mem_iUnion.mp hb
  exact hv z hz (a,b) ⟨a.property,b.property⟩ ⟨ha,hb⟩

-- A true lock gives a site of the first colour off any prescribed diameter.
private lemma GLextra {p : ℂ} {a b : Hue} (h : ¬ C.Strong {a,b} p) (hb : b ∈ C.L p)
    (x : ℂ) : ∃ z ∈ C.Q a, dist p z = 1 ∧ z ≠ x ∧ z+x ≠ p+p := by
  unfold Strong at h
  push Not at h
  obtain ⟨w,d,s⟩ := h
  let T : Set ℂ := {x,p+p-x} \ {w}
  let U := interior {z | C.L z ⊆ C.L w} ∩ Tᶜ
  have ft : T.Finite := ((finite_singleton (p+p-x)).insert x).subset sdiff_subset
  have ho : IsOpen U := isOpen_interior.inter ft.isClosed.isOpen_compl
  have hw : w ∈ U := ⟨mem_interior_iff_mem_nhds.mpr (C.upper w),fun k => k.2 rfl⟩
  have hc : IsPreconnected (sphere p 1) := isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) _ _
  have H : ∃ z ∈ sphere p 1, z ∈ U ∧ z ≠ w := by
    by_contra! n
    have cov : sphere p 1 ⊆ {w} ∪ Uᶜ := fun z hz => or_iff_not_imp_right.mpr
      (fun he => n z hz (not_not.mp he))
    have hy : p+p-w ∈ sphere p 1 := by
      rw [mem_sphere,dist_eq_norm_sub,show p+p-w-p = p-w by abel,← dist_eq_norm_sub,d]
    have ny : p+p-w ∉ U := by
      intro k
      have e := n _ hy k
      have : p = w := by linear_combination e/2
      simp [this] at d
    obtain ⟨z,_,ez,nz⟩ := isPreconnected_closed_iff.mp hc _ _ isClosed_singleton ho.isClosed_compl
      cov ⟨w,mem_sphere.mpr (by rwa [dist_comm]),rfl⟩ ⟨_,hy,ny⟩
    exact nz ((show z = w from ez).symm ▸ hw)
  obtain ⟨z,hz,⟨zu,zt⟩,ne⟩ := H
  have e : dist p z = 1 := (dist_comm _ _).trans hz
  have es : C.L z ⊆ C.L w := interior_subset zu
  refine ⟨z,?_,e,fun k => zt ⟨Or.inl k,ne⟩,fun k => zt ⟨Or.inr (eq_sub_of_add_eq k),ne⟩⟩
  by_contra ha
  exact C.singleton b hb z e fun i hi => (show i = a ∨ i = b from s (es hi)).resolve_left
    (fun ia => ha (ia ▸ hi))

private noncomputable def GLrad (w z : ℂ) := ‖z-w‖⁻¹ • (z-w) + w

private lemma GLfix {w z : ℂ} (d : dist z w = 1) : GLrad w z = z := by
  rw [dist_eq_norm_sub] at d
  simp [GLrad,d]

-- Near a point on a unit circle, radial projection from nearby centres produces
-- connected arcs inside the prescribed patch, with uniform neighbourhood sizes.
private lemma GLarc {p w : ℂ} (d : dist p w = 1) {U : Set ℂ} (hu : U ∈ 𝓝 p) :
    ∃ V ∈ 𝓝 p, ∀ᶠ t in 𝓝 w, ∃ S : Set ℂ, IsPreconnected S ∧ S ⊆ U ∩ sphere t 1 ∧
      V ∩ sphere t 1 ⊆ S := by
  have h : ‖p-w‖ ≠ 0 := by rw [← dist_eq_norm_sub,d]; norm_num
  have c : ContinuousAt (fun a : ℂ × ℂ => GLrad a.2 a.1) (p,w) := by
    unfold GLrad; fun_prop (disch := exact h)
  have E : ∀ᶠ a : ℂ × ℂ in 𝓝 (p,w), GLrad a.2 a.1 ∈ U ∧ ‖a.1-a.2‖ ≠ 0 :=
    (c.eventually (show ∀ᶠ y in 𝓝 (GLrad w p), y ∈ U by rwa [GLfix d])).and
      ((isOpen_ne_fun (continuous_fst.sub continuous_snd).norm continuous_const).mem_nhds h)
  obtain ⟨A,hA,B,hB,H⟩ := mem_nhds_prod_iff.mp E
  obtain ⟨r,hr,sr⟩ := Metric.mem_nhds_iff.mp hA
  refine ⟨ball p r,ball_mem_nhds _ hr,?_⟩
  filter_upwards [hB] with t ht
  have P (x) (hx : x ∈ ball p r) : GLrad t x ∈ U ∧ ‖x-t‖ ≠ 0 := H (a := (x,t)) ⟨sr hx,ht⟩
  refine ⟨GLrad t '' ball p r,(convex_ball _ _).isPreconnected.image _ ?_,?_,?_⟩
  · intro x hx
    apply ContinuousAt.continuousWithinAt
    unfold GLrad
    fun_prop (disch := exact (P x hx).2)
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨(P x hx).1,?_⟩
    rw [mem_sphere,dist_eq_norm_sub,GLrad,add_sub_cancel_right,norm_smul,
      Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (P x hx).2]
  · exact fun z hz => ⟨z,hz.1,GLfix hz.2⟩

private lemma GLpure {p : ℂ} {a b c d : Hue} (hp : C.L p = {a,b,c,d})
    (hb : ¬ C.Strong {a,b} p) (hc : ¬ C.Strong {a,c} p) :
    ∀ᶠ y in 𝓝 p, y ∈ C.Q a → y ∉ C.Q d → y ∈ interior (C.Q a) := by
  filter_upwards [C.upper p,(C.closedStrong _).isOpen_compl.mem_nhds hb,
    (C.closedStrong _).isOpen_compl.mem_nhds hc] with y sub nb nc ya yd
  have uniq : C.L y ⊆ {a} := by
    intro i hi
    by_contra n
    obtain ⟨j,_,k,hk,rfl',nk,s⟩ := C.linked y {a} a i ya hi rfl n
    have e : j = a := rfl'
    subst j
    have eq := sub hk
    rw [hp] at eq
    rcases eq with rfl|rfl|rfl|rfl
    · exact nk rfl
    · exact nb s
    · exact nc s
    · exact yd hk
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [C.upper y] with z hz
  obtain ⟨j,hj⟩ := C.cover z
  obtain rfl : j = a := uniq (hz hj)
  exact hj

private lemma GLban {p : ℂ} {a b d : Hue} (hb : ¬ C.Strong {a,b} p) (bp : b ∈ C.L p)
    (hp : ∀ᶠ y in 𝓝 p, y ∈ C.Q a → y ∉ C.Q d → y ∈ interior (C.Q a)) :
    ∀ᶠ x in 𝓝 p, ∀ v ∈ sphere (0 : ℂ) 1, ‖v‖ = 1 → x ∈ C.Q a → x+v ∉ interior (C.Q d) := by
  apply (isCompact_sphere (0:ℂ) 1).eventually_forall_of_forall_eventually
  intro v hv
  rw [mem_sphere,dist_zero_right] at hv
  have e : dist p (p+v) = 1 := by simp [dist_eq_norm_sub,hv]
  obtain ⟨z,za,dz,nz,na⟩ := C.GLextra hb bp (p+v)
  let U := {y | y ∈ C.Q a → y ∉ C.Q d → y ∈ interior (C.Q a)}
  obtain ⟨V,hV,F⟩ := GLarc e (U := U) hp
  have M := GLmeet dz e nz na hV
  have ct : ContinuousAt (fun t : ℂ × ℂ => t.1+t.2) (p,v) := by fun_prop
  have cs : ContinuousAt (fun t : ℂ × ℂ => (z,t.1+t.2)) (p,v) := by fun_prop
  filter_upwards [ct.eventually F,cs.eventually M,continuousAt_fst.eventually
    (show ∀ᶠ x in 𝓝 p, x ∈ V from hV)] with t ft mt xt hu ha hd
  obtain ⟨S,conn,sub,vs⟩ := ft
  obtain ⟨q,qv,qz,qt⟩ := mt
  have H : ∀ y ∈ S, y ∈ C.Q a → y ∈ interior (C.Q a) := by
    intro y hy ya
    exact (sub hy).1 ya (fun yd => C.avoid d y _ yd hd (sub hy).2)
  have xmem : t.1 ∈ S := vs ⟨xt,mem_sphere.mpr (by simp [dist_eq_norm_sub,hu])⟩
  have inc : S ⊆ interior (C.Q a) := conn.subset_of_closure_inter_subset isOpen_interior
    ⟨_,xmem,H _ xmem ha⟩ (fun y hy => H y hy.2 (by rw [C.reg]; exact hy.1))
  exact C.avoid a z q za (inc (vs ⟨qv,qt⟩)) ((dist_comm _ _).trans qz)

/-- A colour with only one possible strong neighbour is locally contained in it. -/
theorem leaf (m : C.Maximal) {p : ℂ} {a b c d : Hue} (hp : C.L p = {a,b,c,d})
    (hd : ({a,b,c,d} : Set Hue).ncard = 4) (hb : ¬ C.Strong {a,b} p)
    (hc : ¬ C.Strong {a,c} p) : ∀ᶠ y in 𝓝 p, y ∈ C.Q a → y ∈ C.Q d := by
  have h := C.GLpure hp hb hc
  have f := C.GLban hb (by rw [hp]; simp) h
  filter_upwards [h,eventually_eventually_nhds.mpr f] with x hx fx xa
  by_contra xd
  have nx : x ∉ interior (C.Q d) := fun j => xd (interior_subset j)
  rw [m, not_not] at nx
  obtain ⟨y,yd,e⟩ := nx
  have v : ‖y-x‖ = 1 := by rwa [dist_comm,dist_eq_norm_sub] at e
  have cy : y ∈ closure (interior (C.Q d)) := by rwa [← C.reg]
  have ct : ContinuousAt (fun z : ℂ => x-y+z) y := by fun_prop
  have ev := (isOpen_interior.eventually_mem (hx xa xd)).and fx
  rw [← sub_add_cancel x y] at ev
  obtain ⟨z,hz,za,bn⟩ := ((mem_closure_iff_frequently.mp cy).and_eventually
    (ct.eventually ev)).exists
  exact bn (y-x) (by rwa [mem_sphere,dist_zero_right]) v (interior_subset za)
    (by rwa [show x-y+z+(y-x) = z by abel])

end Erdos508.Geom.Cover
