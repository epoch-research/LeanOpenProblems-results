import Mathlib

open Set

namespace Square13

/-- Robust exclusion of a repeated angular pair at one sixth-turn. -/
def Gap (s : Set ℝ) : Prop := ∀ x ∈ s, x + 1 ∉ s

private theorem slots {s : Set ℝ} (hs : IsClosed s) (hg : Gap s)
    {a b : ℝ} (h : a < b) (hh : ∀ x ∈ Ioo a b, x ∈ s ∨ x + 1 ∈ s) :
    Icc a b ⊆ s ∨ ∀ x ∈ Icc a b, x + 1 ∈ s := by
  let t : Set ℝ := (fun x : ℝ ↦ x + 1) ⁻¹' s
  have ht : IsClosed t := hs.preimage (continuous_id.add continuous_const)
  have hc : Icc a b ⊆ s ∪ t := by
    rw [← closure_Ioo h.ne]
    exact closure_minimal (fun x hx ↦ hh x hx) (hs.union ht)
  suffices Icc a b ⊆ s ∨ Icc a b ⊆ t from this
  apply isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Icc s t hs ht hc
  exact eq_empty_iff_forall_notMem.2 fun x hx ↦ hg x hx.2.1 hx.2.2

private theorem extendI {a b : ℝ} {s : Set ℝ} (hab : a < b) (hs : IsClosed s)
    (hc : Ioo a b ⊆ s) : Icc a b ⊆ s := by
  rw [← closure_Ioo hab.ne]
  exact closure_minimal hc hs

private theorem notWide {s : Set ℝ} (hs : IsClosed s) (hg : Gap s) (a : ℝ)
    (h : ∀ x ∈ Ioo a (a + 1), x ∈ s ∨ x + 1 ∈ s) : False := by
  have ha : a ∈ Icc a (a + 1) := ⟨le_rfl, by linarith⟩
  have hb : a + 1 ∈ Icc a (a + 1) := ⟨by linarith, le_rfl⟩
  rcases slots hs hg (by linarith : a < a+1) h with H|H
  · exact hg a (H ha) (H hb)
  · exact hg (a + 1) (H a ha) (H (a + 1) hb)

private theorem shortSlot {s : Set ℝ} (hs : IsClosed s) (hg : Gap s)
    (a b : ℝ) (ha : a < b) (hb : b < a + 1)
    (hh : ∀ x ∈ Ioo a b, x ∈ s ∨ x+1 ∈ s) (hfull : Ioo b (a+1) ⊆ s) : False := by
  have hc := extendI hb hs hfull
  rcases slots hs hg ha hh with h|h
  · exact hg a (h ⟨le_rfl, ha.le⟩) (hc ⟨hb.le,le_rfl⟩)
  · exact hg b (hc ⟨le_rfl,hb.le⟩) (h b ⟨ha.le,le_rfl⟩)

/-- No two closed angular masks, each robustly avoiding a one-step repeat, can jointly
meet every adjacent pair when the masks live in complementary projective bands.
The coordinate is measured in sixth-turns. In fact only two periods of width 3 are used. -/
theorem noBands {A B : Set ℝ} (hA : IsClosed A) (hB : IsClosed B)
    (gA : Gap A) (gB : Gap B) (w : ℝ) 
    (notB : ∀ x : ℝ, (x ∈ Ioo 0 w ∨ x ∈ Ioo 3 (3+w)) → x ∉ B)
    (notA : ∀ x : ℝ, x ∈ Ioo w 3 → x ∉ A)
    (hit : ∀ x : ℝ, x ∈ A ∨ x ∈ B ∨ x + 1 ∈ A ∨ x + 1 ∈ B) : False := by
  have atw {x} (hx : x ∉ B) (hx' : x + 1 ∉ B) : x ∈ A ∨ x + 1 ∈ A := by
    rcases hit x with h|h|h|h <;> tauto
  have btw {x} (hx : x ∉ A) (hx' : x + 1 ∉ A) : x ∈ B ∨ x + 1 ∈ B := by
    rcases hit x with h|h|h|h <;> tauto
  have wlo : 1 < w := by
    by_contra! h
    apply notWide hB gB w
    rintro x ⟨hl,hu⟩
    exact btw (notA _ ⟨hl, by linarith⟩) (notA _ ⟨by linarith,by linarith⟩)
  have whi : w < 2 := by
    by_contra! h
    apply notWide hA gA 0
    rintro x ⟨hl,hu⟩
    exact atw (notB _ (.inl ⟨hl,by linarith⟩)) (notB _ (.inl ⟨by linarith,by linarith⟩))
  have bpair := slots hB gB whi (fun x (hx : x ∈ Ioo w 2) ↦
    btw (notA _ ⟨hx.1, by linarith [hx.2]⟩) (notA _ ⟨by linarith [hx.1],by linarith [hx.2]⟩))
  rcases bpair with b1|b2
  · apply shortSlot hA gA 3 (2+w) (by linarith) (by linarith)
    · rintro x ⟨hl,hu⟩
      exact atw (notB _ (.inr ⟨hl, by linarith⟩)) (notB _ (.inr ⟨by linarith,by linarith⟩))
    · rintro x ⟨hl,hu⟩
      have hxb : x-2 ∈ B := b1 ⟨by linarith,by linarith⟩
      have hxb' : x-1 ∉ B := by convert gB _ hxb using 1 <;> ring_nf
      rcases hit (x-1) with h|h|h|h
      · exact (notA _ ⟨by linarith,by linarith⟩ h).elim
      · exact (hxb' h).elim
      · convert h using 1 <;> ring
      · exact (notB _ (.inr ⟨by linarith,by linarith⟩) (by convert h using 1 <;> ring)).elim
  · apply shortSlot hA gA 0 (w-1) (by linarith) (by linarith)
    · rintro x ⟨hl,hu⟩
      exact atw (notB _ (.inl ⟨hl, by linarith⟩)) (notB _ (.inl ⟨by linarith,by linarith⟩))
    · rintro x ⟨hl,hu⟩
      have hxb := b2 (x+1) ⟨by linarith,by linarith⟩
      rcases hit x with h|h|h|h
      · exact h
      · exact (notB _ (.inl ⟨by linarith,by linarith⟩) h).elim
      · exact (notA _ ⟨by linarith,by linarith⟩ h).elim
      · exact (gB (x+1) h hxb).elim

end Square13

open Set Filter Topology

namespace Square13

noncomputable def ray (t : ℝ) : ℂ := Circle.exp t

@[simp] lemma ray_re (t : ℝ) : (ray t).re = Real.cos t := Complex.exp_ofReal_mul_I_re t
@[simp] lemma ray_im (t : ℝ) : (ray t).im = Real.sin t := Complex.exp_ofReal_mul_I_im t
@[simp] lemma ray_norm (t : ℝ) : ‖ray t‖ = 1 := Circle.norm_coe _
@[continuity, fun_prop] lemma continuous_ray : Continuous ray := by
  unfold ray
  exact continuous_subtype_val.comp Circle.exp.continuous

def Sweep (K : Set ℂ) : Prop := ∀ (X : Set ℂ), X ⊆ K → IsPreconnected X → ∀ (z : ℂ),
  (∃ x ∈ X, dist z x < 1) → (∃ y ∈ X, 1 < dist z y) → z ∉ K

/-- Sweeping a connected part of a closed hue strictly across a circle excludes
that hue from a neighborhood of the center. -/
theorem sweep_closure {O : Set ℂ} (h : ∀ x ∈ O, ∀ y ∈ closure O, dist x y ≠ 1) : Sweep (closure O) := by
  intro X hX hc z ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩ hz
  have hboth : ∀ᶠ w in 𝓝 z, dist w x < 1 ∧ 1 < dist w y := by
    exact ((continuous_id.dist continuous_const).continuousAt.eventually_lt continuousAt_const hx').and
      (continuousAt_const.eventually_lt (continuous_id.dist continuous_const).continuousAt hy')
  obtain ⟨w,hwo,hw⟩ := (mem_closure_iff_frequently.mp hz |>.and_eventually hboth).exists
  obtain ⟨b,hb,hb'⟩ := hc.intermediate_value hx hy (continuous_const.dist continuous_id).continuousOn
    (show 1 ∈ Icc (dist w x) (dist w y) from ⟨hw.1.le,hw.2.le⟩)
  exact h w hwo b (hX hb) hb'

/-- A nonzero angular derivative means the curved trace crosses, rather than
is tangent to, a unit circle. -/
theorem excludes_at_arc {K : Set ℂ} (hs : Sweep K) {p z : ℂ} {t : ℝ}
    (hK : ∀ᶠ s in 𝓝 t, p + ray s ∈ K) (hd : dist z (p+ray t) = 1)
    (ht : (z-p).re * Real.sin t - (z-p).im * Real.cos t ≠ 0) : z ∉ K := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hK
  let X : Set ℂ := (fun x : ℝ ↦ p+ray x) '' Metric.ball t r
  have hX : X ⊆ K := by rintro _ ⟨s,hs,rfl⟩; exact hsub hs
  have hc : IsPreconnected X := Metric.isPreconnected_ball.image _ (continuous_const.add continuous_ray).continuousOn
  let F : ℝ → ℝ := fun s ↦ ((z-p).re - Real.cos s)^2 + ((z-p).im - Real.sin s)^2
  have hF (s : ℝ) : F s = dist z (p+ray s)^2 := by
    rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply]
    simp [F,Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
    ring
  have dF : HasDerivAt F (2*((z-p).re*Real.sin t - (z-p).im*Real.cos t)) t := by
    convert ((((Real.hasDerivAt_cos t).const_sub (z-p).re).pow 2).add
      (((Real.hasDerivAt_sin t).const_sub (z-p).im).pow 2)) using 1 <;> first | rfl | ring
  have dne : deriv F t ≠ 0 := by rw [dF.deriv]; exact mul_ne_zero (by norm_num) ht
  apply hs X hX hc
  · by_contra! hh
    apply dne
    apply IsLocalMin.deriv_eq_zero
    filter_upwards [Metric.ball_mem_nhds t hr] with s hs'
    have hdist := hh (p+ray s) ⟨s,hs',rfl⟩
    rw [hF,hF,hd]
    nlinarith only [hdist,sq_nonneg (dist z (p+ray s)-1)]
  · by_contra! hh
    apply dne
    apply IsLocalMax.deriv_eq_zero
    filter_upwards [Metric.ball_mem_nhds t hr] with s hs'
    have hdist := hh (p+ray s) ⟨s,hs',rfl⟩
    rw [hF,hF,hd]
    exact pow_le_pow_left₀ dist_nonneg hdist 2

/-- On an open arc there is a direction transverse to any given nonzero vector. -/
theorem exists_transverse {B : Set ℝ} (hBo : IsOpen B) (hn : B.Nonempty) {w : ℂ} (hw : w ≠ 0) :
    ∃ t ∈ B, w.re * Real.sin t - w.im * Real.cos t ≠ 0 := by
  by_contra! hab
  obtain ⟨t,ht⟩ := hn
  have heq : (fun x ↦ w.re * Real.sin x - w.im * Real.cos x) =ᶠ[𝓝 t] fun _ ↦ 0 := by
    filter_upwards [hBo.mem_nhds ht] with x hx
    exact hab _ hx
  have h0 := hab _ ht
  have d := ((Real.hasDerivAt_sin t).const_mul w.re).sub ((Real.hasDerivAt_cos t).const_mul w.im)
  have h1 : w.re * Real.cos t - w.im * -Real.sin t = 0 := by
    rw [← d.deriv]
    change deriv (fun x ↦ w.re * Real.sin x - w.im * Real.cos x) t = 0
    rw [heq.deriv_eq]
    simp
  apply hw; apply Complex.ext
  · simp only [Complex.zero_re]
    linear_combination (Real.sin t) * h0 + (Real.cos t) * h1 - (w.re)*(Real.sin_sq_add_cos_sq t)
  · simp only [Complex.zero_im]
    linear_combination -(Real.cos t) * h0 + (Real.sin t) * h1 - (w.im)*(Real.sin_sq_add_cos_sq t)

/-- A unit-separated pair of translates of a common open circular arc cannot
both lie in the same (closed, regular) hue. -/
theorem disallow_arc_translates {K : Set ℂ} (hs : Sweep K) {B : Set ℝ} (hBo : IsOpen B)
    (hn : B.Nonempty) {p q : ℂ} (hk : ∀ t ∈ B, p+ray t ∈ K ∧ q+ray t ∈ K) : dist p q ≠ 1 := by
  intro hd
  have hw : p-q ≠ 0 := by rintro h; simp [dist_eq_norm,h] at hd
  obtain ⟨t,ht,ht'⟩ := exists_transverse hBo hn hw
  have hK : ∀ᶠ s in 𝓝 t, q+ray s ∈ K := by
    filter_upwards [hBo.mem_nhds ht] with s hs
    exact (hk _ hs).2
  apply excludes_at_arc hs hK (z := p+ray t) (by simpa using hd) _ (hk _ ht).1
  simpa [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im] using show
      (p.re + Real.cos t - q.re)*Real.sin t - (p.im + Real.sin t-q.im)*Real.cos t ≠ 0 from by
    intro hh; apply ht'; simp [Complex.sub_re,Complex.sub_im]; linear_combination hh

/-- Taking the angular closure of the first family retains the strict-gap property. -/
theorem robust_sum_gap {K : Set ℂ} (hc : IsClosed K) (hs : Sweep K) {A B : Set ℝ}
    (hBo : IsOpen B) (hn : B.Nonempty) (p : ℂ) (hK : ∀ a ∈ A, ∀ b ∈ B, p+ray a+ray b ∈ K)
    {a a' : ℝ} (ha : a ∈ closure A) (ha' : a' ∈ closure A) : dist (ray a) (ray a') ≠ 1 := by
  have hh (b) (hb : b ∈ B) : closure A ⊆ {x | p+ray x+ray b ∈ K} := by
    exact closure_minimal (fun x hx ↦ hK _ hx _ hb) (hc.preimage ((continuous_const.add continuous_ray).add continuous_const))
  simpa using disallow_arc_translates hs hBo hn (p := p+ray a) (q := p+ray a')
    (fun b hb ↦ ⟨hh b hb ha,hh b hb ha'⟩)

end Square13

open Set Filter Topology

namespace Square13

noncomputable def wheel (a : ℝ) : ℂ := ray (a*Real.pi/3)
@[simp] theorem wheel_norm (a : ℝ) : ‖wheel a‖=1 := ray_norm _
@[fun_prop,continuity] theorem continuous_wheel : Continuous wheel := by unfold wheel; fun_prop

theorem wheel_step (a : ℝ) : dist (wheel a) (wheel (a+1)) = 1 := by
  have h_add : wheel (a+1) = wheel a * ray (Real.pi/3) := by
    simp only [wheel, ray, show (a+1)*Real.pi/3 = a*Real.pi/3 + Real.pi/3 by ring,
      Circle.exp_add, Circle.coe_mul]
  rw [dist_eq_norm,h_add, ← mul_one (wheel a), mul_assoc, one_mul, ← mul_sub, norm_mul, wheel_norm,one_mul]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  nlinarith [Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)]

private theorem rad_of_step {B : Set ℝ} (h : IsOpen B) : IsOpen {t : ℝ | 3*t/Real.pi ∈ B} :=
  h.preimage (by fun_prop)

theorem gap_of_sums {K : Set ℂ} (hc : IsClosed K) (hs : Sweep K) {A B : Set ℝ}
    (hBo : IsOpen B) (hn : B.Nonempty) (p : ℂ) (hK : ∀ a ∈ A, ∀ b ∈ B, p+wheel a+wheel b ∈ K) :
    Gap (closure A) := by
  let α := fun x : ℝ ↦ x*Real.pi/3
  let B' := {x : ℝ | 3*x/Real.pi ∈ B}
  have hα (b) : 3*α b / Real.pi = b := by dsimp [α]; field_simp
  have hβ (x) : α (3*x/Real.pi) = x := by dsimp [α]; field_simp
  have hh : ∀ x ∈ α '' A, ∀ y ∈ B', p+ray x+ray y ∈ K := by
    rintro x ⟨a,ha,rfl⟩ y hy
    convert hK a ha _ hy using 1
    change p+ray (α a)+ray y=p+ray (α a)+ray (α (3*y/Real.pi))
    rw [hβ]
  have hm : ∀ x ∈ closure A, α x ∈ closure (α '' A) := by
    intro x hx
    exact (image_closure_subset_closure_image (show Continuous α by fun_prop)) (mem_image_of_mem _ hx)
  intro x hx hx'
  exact robust_sum_gap hc hs (rad_of_step hBo)
    ⟨α hn.choose,by change 3*α hn.choose/Real.pi ∈ B; rw [hα]; exact hn.choose_spec⟩
    p hh (hm _ hx) (hm _ hx') (wheel_step x)

end Square13

open Set Filter Topology
namespace Square13

/-- A closed projective angle band in sixth-turn units. -/
def Strip (l r : ℝ) := {x : ℝ | ∃ k : ℤ, x-k*3 ∈ Icc l r}

private lemma strip_avoids {l r x : ℝ} (h : x∈Ioo l r) (n : ℤ) : x+n*3 ∉ Strip r (l+3) := by
  rintro ⟨k,lo,hi⟩
  rcases lt_or_ge k n with hlt|hge
  · have hh : (k:ℝ) + 1 ≤ n := by exact_mod_cast (show k+1 ≤ n by omega)
    linarith [h.1]
  · have hh : (n:ℝ) ≤ k := by exact_mod_cast hge
    linarith [h.2]

/-- Main angular contradiction for nonempty complementary projective masks.
The only geometric premise is that all pair sums are in the same swept closed hue. -/
theorem no_matching_strips {A B : Set ℝ} (oa : IsOpen A) (ob : IsOpen B)
    (nea : A.Nonempty) (neb : B.Nonempty) {l r : ℝ} (aBand : A ⊆ Strip l r)
    (bBand : B ⊆ Strip r (l+3)) {K : Set ℂ} (kc : IsClosed K) (ks : Sweep K) {p : ℂ}
    (hsum : ∀ a∈A, ∀ b∈B, p+wheel a+wheel b ∈ K)
    (hh : Dense {x : ℝ | x∈A ∨ x∈B ∨ x+1∈A ∨ x+1∈B}) : False := by
  let g := fun x : ℝ ↦ l+x
  have cg : Continuous g := continuous_const.add continuous_id
  let A' := g ⁻¹' closure A
  let B' := g ⁻¹' closure B
  have cA : IsClosed A' := isClosed_closure.preimage cg
  have cB : IsClosed B' := isClosed_closure.preimage cg
  have gaa := gap_of_sums kc ks ob neb p hsum
  have gbb := gap_of_sums kc ks oa nea p (fun b hb a ha ↦ by simpa [add_right_comm] using hsum a ha b hb)
  have ih : ∀ {s t : Set ℝ}, IsOpen s → Disjoint s t → Disjoint s (closure t) := by
    intro s t os hst; rw [Set.disjoint_left]; intro x hx hx'
    exact (mem_closure_iff_nhds.mp hx' s (os.mem_nhds hx)).ne_empty hst.inter_eq
  apply noBands cA cB (fun x hx ↦ by simpa [A',g,add_assoc] using gaa (g x) hx)
    (fun x hx ↦ by simpa [B',g,add_assoc] using gbb (g x) hx) (r-l)
  · rintro x (⟨hl,hr⟩|⟨hl,hr⟩)
    · have hdis : Disjoint (Ioo l r) B := Set.disjoint_left.mpr fun y hy hB ↦ strip_avoids hy 0 (by simpa using bBand hB)
      exact Set.disjoint_left.mp (ih isOpen_Ioo hdis) ⟨show l<l+x by linarith,show l+x<r by linarith⟩
    · have hdis : Disjoint (Ioo (l+3) (r+3)) B := by
        rw [Set.disjoint_left]; rintro y ⟨hl',hr'⟩ hB
        exact strip_avoids (x := y-3) (l := l) (r := r) ⟨by linarith,by linarith⟩ 1 (by convert bBand hB using 1; norm_num)
      exact Set.disjoint_left.mp (ih isOpen_Ioo hdis) ⟨show l+3<l+x by linarith,show l+x<r+3 by linarith⟩
  · rintro x ⟨hl,hr⟩
    have hdis : Disjoint (Ioo r (l+3)) A := by
      rw [Set.disjoint_left]; rintro y ⟨hl',hr'⟩ ha
      apply strip_avoids (x := y) (l := r) (r := l+3) ⟨hl',hr'⟩ 0
      obtain ⟨k,lo,hi⟩ := aBand ha
      refine ⟨k-1,?_,?_⟩ <;> push_cast <;> linarith
    exact Set.disjoint_left.mp (ih isOpen_Ioo hdis) ⟨show r<l+x by linarith,show l+x<l+3 by linarith⟩
  · let u := closure A ∪ (closure B ∪ (((fun x : ℝ ↦ x+1) ⁻¹' closure A) ∪
      ((fun x : ℝ ↦ x+1) ⁻¹' closure B)))
    have hu : IsClosed u := isClosed_closure.union (isClosed_closure.union ((isClosed_closure.preimage
      (continuous_id.add continuous_const)).union (isClosed_closure.preimage (continuous_id.add continuous_const))))
    have sub : {x : ℝ | x∈A ∨ x∈B ∨ x+1∈A ∨ x+1∈B} ⊆ u := by
      intro x h
      rcases h with h|h|h|h
      · exact Or.inl (subset_closure h)
      · exact Or.inr (.inl (subset_closure h))
      · exact Or.inr (.inr (.inl (subset_closure h)))
      · exact Or.inr (.inr (.inr (subset_closure h)))
    intro x
    exact (by simpa only [A',B',mem_preimage,g,←add_assoc] using show
      l+x∈closure A ∨ l+x∈closure B ∨ l+x+1∈closure A ∨ l+x+1∈closure B from closure_minimal sub hu (hh _))

end Square13
#print axioms Square13.no_matching_strips
