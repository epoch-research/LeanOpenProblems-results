import Submission.HN.HNTemp.RibbonBase

noncomputable section
open Complex Real Filter Set
open scoped Topology ContDiff
namespace HNRibbon

/-- Centered sum near the ordered pair of unit rays at 0 and β. -/
def pair (β : ℝ) (p : ℝ × ℝ) : ℂ := cis p.1 + cis (β+p.2)
@[fun_prop] theorem smooth_pair {n : WithTop ℕ∞} (β : ℝ) : ContDiff ℝ n (pair β) := by
  unfold pair
  fun_prop

private def L0 (β : ℝ) : (ℝ × ℝ) →L[ℝ] ℂ := fderiv ℝ (pair β) 0

private theorem L0_apply (β : ℝ) (p : ℝ × ℝ) :
    L0 β p = p.1 • I + p.2 • (I * cis β) := by
  have h1 := (derivative_cis (0:ℝ×ℝ).1).hasFDerivAt.comp (0:ℝ×ℝ) hasFDerivAt_fst
  have h2 := (derivative_cis (β + (0:ℝ×ℝ).2)).hasFDerivAt.comp (f:=fun p : ℝ×ℝ => β+p.2) (0:ℝ×ℝ)
    ((hasFDerivAt_snd (𝕜:=ℝ) (p:=(0:ℝ×ℝ))).const_add β)
  have ht := congrArg (fun f : (ℝ×ℝ) →L[ℝ] ℂ => f p) (h1.add h2).fderiv
  conv_lhs at ht => change L0 β p
  simpa using ht

private theorem L0_inj (β : ℝ) (hβ : Real.sin β ≠ 0) : Function.Injective (L0 β) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x,y⟩ h
  rw [L0_apply] at h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [Complex.mul_re, Complex.mul_im] at hr hi
  have hy : y = 0 := by rcases hr with hr | hr <;> tauto
  simp_all

private theorem L0_surj (β : ℝ) (hβ : Real.sin β ≠ 0) : Function.Surjective (L0 β) := by
  intro z
  refine ⟨(z.im + z.re / Real.sin β * Real.cos β, -z.re / Real.sin β), ?_⟩
  rw [L0_apply]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, cis_re, cis_im, smul_eq_mul] <;> field_simp <;> ring

private noncomputable def E0 (β : ℝ) (hβ : Real.sin β ≠ 0) : (ℝ×ℝ) ≃L[ℝ] ℂ :=
  (LinearEquiv.ofBijective (L0 β).toLinearMap ⟨L0_inj β hβ,L0_surj β hβ⟩).toContinuousLinearEquiv

private theorem hasDeriv_pair (β : ℝ) (hβ : Real.sin β ≠ 0) :
    HasFDerivAt (pair β) ((E0 β hβ) : (ℝ×ℝ) →L[ℝ] ℂ) 0 := by
  exact ((smooth_pair (n:=1) β).differentiable one_ne_zero).differentiableAt.hasFDerivAt

structure InvPair (β : ℝ) where
  inv : ℂ → ℝ × ℝ
  inv_smooth : ContDiffAt ℝ 2 inv (pair β 0)
  left : ∀ᶠ p in 𝓝 (0:ℝ×ℝ), inv (pair β p) = p
  right : ∀ᶠ z in 𝓝 (pair β 0), pair β (inv z) = z

noncomputable def invPair (β : ℝ) (hβ : Real.sin β ≠ 0) : InvPair β := by
  let hf := (smooth_pair (n:=2) β).contDiffAt (x:=0)
  let hg := hasDeriv_pair β hβ
  let e := hf.toOpenPartialHomeomorph (pair β) hg (by decide)
  have hs : (0:ℝ×ℝ) ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hg _
  have ht : pair β 0 ∈ e.target := hf.image_mem_toOpenPartialHomeomorph_target hg _
  refine { inv := e.symm, inv_smooth := ?_, left := ?_, right := ?_ }
  · exact hf.to_localInverse hg (by decide)
  · filter_upwards [e.open_source.mem_nhds hs] with p hp
    exact e.left_inv hp
  · filter_upwards [e.open_target.mem_nhds ht] with z hz
    exact e.right_inv hz


structure ArcChart (β : ℝ) where
  D : Vars → ℝ
  H : Vars → ℝ
  A : Vars → ℝ
  V : Vars → ℝ
  smoothD : ContDiffAt ℝ 1 D 0
  smoothH : ContDiffAt ℝ 1 H 0
  smoothA : ContDiffAt ℝ 1 A 0
  smoothA₂ : ContDiffAt ℝ 2 A 0
  smoothV : ContDiffAt ℝ 1 V 0
  eqn : ∀ᶠ p : Vars in 𝓝 0,
    cis (D p) + cis (β + H p) = arc β p.2.1 p.1 + cis (β+p.2.2) ∧
    cis (A p) + cis (-β + V p) = arc β p.2.1 p.1 + cis (-β+H p)
  diag : ∀ᶠ p : ℝ×ℝ in 𝓝 0,
    D (p.1,p.2,p.2) = p.2 ∧ H (p.1,p.2,p.2) = p.1 ∧
    A (p.1,p.2,p.2) = p.1 ∧ V (p.1,p.2,p.2) = p.2

noncomputable def arcChart {β : ℝ} (hβ : sixty β) : ArcChart β := by
  let c := invPair β (sin_ne_of_sixty hβ)
  let e := invPair (-β) (by simpa using (sin_ne_of_sixty hβ))
  let z : Vars → ℂ := fun p => arc β p.2.1 p.1
  let y : Vars → ℂ := fun p => z p + cis (β+p.2.2)
  let l : Vars → ℝ × ℝ := fun p => c.inv (y p)
  let W : Vars → ℂ := fun p => z p + cis (-β+(l p).2)
  let m : Vars → ℝ × ℝ := fun p => e.inv (W p)
  have hz0 : z 0 = 1 := arc_zero hβ
  have hy0 : y 0 = pair β 0 := by simp [y, hz0, pair]
  have hc0 := c.left.self_of_nhds
  have hl0 : l 0 = 0 := by simpa only [l, hy0] using hc0
  have hW0 : W 0 = pair (-β) 0 := by simp [W,hz0,hl0,pair]
  have hz : ContDiffAt ℝ 2 z 0 := by unfold z arc; fun_prop
  have hy : ContDiffAt ℝ 2 y 0 := by dsimp only [y]; fun_prop
  have hl : ContDiffAt ℝ 2 l 0 := (hy0 ▸ c.inv_smooth : ContDiffAt ℝ 2 c.inv (y 0)).comp 0 hy
  have hW : ContDiffAt ℝ 2 W 0 := by dsimp only [W]; fun_prop
  have hm : ContDiffAt ℝ 2 m 0 := (hW0 ▸ e.inv_smooth : ContDiffAt ℝ 2 e.inv (W 0)).comp 0 hW
  refine { D := fun p => (l p).1, H := fun p => (l p).2,
           A := fun p => (m p).1, V := fun p => (m p).2,
           smoothD := hl.fst.of_le (by decide), smoothH := hl.snd.of_le (by decide), smoothA := hm.fst.of_le (by decide), smoothA₂ := hm.fst, smoothV := hm.snd.of_le (by decide),
           eqn := ?_, diag := ?_ }
  · have hy' : Tendsto y (𝓝 0) (𝓝 (pair β 0)) := hy0 ▸ hy.continuousAt
    have hW' : Tendsto W (𝓝 0) (𝓝 (pair (-β) 0)) := hW0 ▸ hW.continuousAt
    filter_upwards [hy'.eventually c.right, hW'.eventually e.right] with p hp hq
    exact ⟨hp,hq⟩
  · have hs : Tendsto (Prod.swap : ℝ × ℝ → ℝ × ℝ) (𝓝 0) (𝓝 0) := continuous_swap.continuousAt
    filter_upwards [hs.eventually c.left, e.left] with p hp hq
    have hya : y (p.1,p.2,p.2) = pair β p.swap := by
      change cis (β+p.1) + cis (-β+p.2) + cis (β+p.2) = cis p.2 + cis (β+p.1)
      linear_combination root_sum hβ p.2
    have hlp : l (p.1,p.2,p.2) = p.swap := by rw [show l _ = c.inv (y _) from rfl, hya]; exact hp
    have hWa : W (p.1,p.2,p.2) = pair (-β) p := by
      simp only [W,hlp,Prod.snd_swap,z,arc,pair]
      linear_combination root_sum hβ p.1
    have hmp : m (p.1,p.2,p.2) = p := by rw [show m _ = e.inv (W _) from rfl,hWa]; exact hq
    simp [hlp,hmp]


def partW (f : Vars → ℝ) (p : Vars) : ℝ := fderiv ℝ f p (0,0,1)
def partS (f : Vars → ℝ) (p : Vars) : ℝ := fderiv ℝ f p (0,1,0)

lemma has_partW {f : Vars → ℝ} {t s w : ℝ} (h : DifferentiableAt ℝ f (t,s,w)) :
    HasDerivAt (fun u => f (t,s,u)) (partW f (t,s,w)) w :=
  h.hasFDerivAt.comp_hasDerivAt (f:=fun u : ℝ => (t,s,u)) w
    ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)))

lemma has_partS {f : Vars → ℝ} {t s w : ℝ} (h : DifferentiableAt ℝ f (t,s,w)) :
    HasDerivAt (fun u => f (t,u,w)) (partS f (t,s,w)) s :=
  h.hasFDerivAt.comp_hasDerivAt (f:=fun u : ℝ => (t,u,w)) s
    ((hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)))

lemma contin_partW {f : Vars → ℝ} {p : Vars} (h : ContDiffAt ℝ 1 f p) : ContinuousAt (partW f) p :=
  (h.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const

lemma contin_partS {f : Vars → ℝ} {p : Vars} (h : ContDiffAt ℝ 1 f p) : ContinuousAt (partS f) p :=
  (h.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const

private lemma sin_relation {a b c x y z : ℝ}
    (h : x • (I * cis a) + y • (I * cis b) = z • (I * cis c)) :
    y * Real.sin (b-a) = z * Real.sin (c-a) := by
  have hh : (x:ℂ) * cis a + (y:ℂ)*cis b = (z:ℂ)*cis c := by
    simp only [Complex.real_smul] at h
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination h
  have hi := congrArg (fun u : ℂ => (u * cis (-a)).im) hh
  simp only [add_mul,mul_assoc, ← cis_add, add_neg_cancel, cis_zero,mul_one, Complex.add_im,
    Complex.ofReal_im,zero_add,Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,zero_mul,add_zero,cis_im] at hi
  simpa only [sub_eq_add_neg] using hi

private lemma derivative_eqs {β : ℝ} (C : ArcChart β) {t s : ℝ}
    (hn : ∀ᶠ w in 𝓝 s, cis (C.D (t,s,w)) + cis (β + C.H (t,s,w)) = arc β s t + cis (β+w) ∧
      cis (C.A (t,s,w)) + cis (-β + C.V (t,s,w)) = arc β s t + cis (-β+C.H (t,s,w)))
    (hd : C.D (t,s,s)=s ∧ C.H (t,s,s)=t ∧ C.A (t,s,s)=t ∧ C.V (t,s,s)=s)
    (dD : DifferentiableAt ℝ C.D (t,s,s)) (dH : DifferentiableAt ℝ C.H (t,s,s))
    (dA : DifferentiableAt ℝ C.A (t,s,s)) (dV : DifferentiableAt ℝ C.V (t,s,s)) :
    (partW C.D (t,s,s) • (I * cis s) + partW C.H (t,s,s) • (I * cis (β+t)) =
      (1:ℝ) • (I * cis (β+s))) ∧
    (partW C.A (t,s,s) • (I * cis t) + partW C.V (t,s,s) • (I * cis (-β+s)) =
      partW C.H (t,s,s) • (I * cis (-β+t))) := by
  have h1 := (derivative_cis (C.D (t,s,s))).scomp_of_eq (h:=fun w => C.D (t,s,w)) s (has_partW dD) rfl
  have h2 := (derivative_cis (β + C.H (t,s,s))).scomp_of_eq
    (h:=fun w => β+C.H (t,s,w)) s ((has_partW dH).const_add β) rfl
  have h3 := (derivative_cis (β+s)).comp_const_add β s
  have h4 := (derivative_cis (C.A (t,s,s))).scomp_of_eq (h:=fun w => C.A (t,s,w)) s (has_partW dA) rfl
  have h5 := (derivative_cis (-β + C.V (t,s,s))).scomp_of_eq
    (h:=fun w => -β+C.V (t,s,w)) s ((has_partW dV).const_add (-β)) rfl
  have h6 := (derivative_cis (-β + C.H (t,s,s))).scomp_of_eq
    (h:=fun w => -β+C.H (t,s,w)) s ((has_partW dH).const_add (-β)) rfl
  have x1 : HasDerivAt (fun w : ℝ => cis (C.D (t,s,w)) + cis (β+C.H (t,s,w))) _ s := h1.add h2
  have x2 : HasDerivAt (fun w : ℝ => cis (C.A (t,s,w)) + cis (-β+C.V (t,s,w))) _ s := h4.add h5
  have s1 := x1.unique ((h3.const_add (arc β s t)).congr_of_eventuallyEq (hn.mono fun _ hp => hp.1))
  have s2 := x2.unique ((h6.const_add (arc β s t)).congr_of_eventuallyEq (hn.mono fun _ hp => hp.2))
  simpa only [hd.1,hd.2.1,hd.2.2.1,hd.2.2.2,one_smul] using And.intro s1 s2

lemma chart_derivatives {β : ℝ} (C : ArcChart β) : ∀ᶠ p : ℝ × ℝ in 𝓝 0,
    let t := p.1; let s := p.2; let q := (t,s,s)
    partW C.D q * Real.sin (β+t-s) = -Real.sin (s-t) ∧
    partW C.H q * Real.sin (β+t-s) = Real.sin β ∧
    partW C.V q * Real.sin (β+t-s) = partW C.H q * Real.sin β ∧
    partS C.V q + partW C.V q = 1 := by
  let r : ℝ×ℝ → Vars := fun p => (p.1,p.2,p.2)
  have hr : Tendsto r (𝓝 0) (𝓝 0) := by change ContinuousAt r 0; dsimp [r]; fun_prop
  filter_upwards [C.diag.eventually_nhds, hr.eventually C.eqn.eventually_nhds,
    hr.eventually (C.smoothD.eventually (by decide)), hr.eventually (C.smoothH.eventually (by decide)),
    hr.eventually (C.smoothA.eventually (by decide)), hr.eventually (C.smoothV.eventually (by decide))]
    with p hdiag he hD hH hA hV
  rcases p with ⟨t,s⟩
  have h := (derivative_eqs C (t:=t) (s:=s) (Tendsto.eventually
    (show Tendsto (fun w : ℝ => (t,s,w)) (𝓝 s) (𝓝 (r (t,s))) by change ContinuousAt _ s; fun_prop) he)
    hdiag.self_of_nhds (hD.differentiableAt one_ne_zero) (hH.differentiableAt one_ne_zero)
    (hA.differentiableAt one_ne_zero) (hV.differentiableAt one_ne_zero))
  have k1 := sin_relation h.1
  have k2 := sin_relation (Eq.trans (add_comm _ _) h.1 : partW C.H (t,s,s) • (I*cis (β+t)) +
    partW C.D (t,s,s) • (I*cis s) = (1:ℝ) • (I*cis (β+s)))
  have k3 := sin_relation h.2
  have k4 := (hV.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
    (f:=fun u : ℝ => (t,u,u)) s ((hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_id _)))
  have e4 : (fun u => C.V (t,u,u)) =ᶠ[𝓝 s] id := by
    filter_upwards [(show ContinuousAt (fun u : ℝ => (t,u)) s by fun_prop).tendsto.eventually hdiag]
      with u hu using hu.2.2.2
  have k4' := k4.unique ((hasDerivAt_id s).congr_of_eventuallyEq e4)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show s-(β+t) = -(β+t-s) by ring,Real.sin_neg,show β+s-(β+t)=s-t by ring, one_mul] at k2
    linarith
  · simpa only [add_sub_cancel_right,one_mul] using k1
  · rw [show -β+s-t = -(β+t-s) by ring, Real.sin_neg,show -β+t-t = -β by ring, Real.sin_neg] at k3
    linarith
  · change fderiv ℝ C.V (t,s,s) (0,1,0) + fderiv ℝ C.V (t,s,s) (0,0,1) = 1
    rw [← map_add]; simpa [Prod.mk_add_mk,r] using k4'


lemma ArcChart.derivatives_zero {β : ℝ} (C : ArcChart β) (hβ : Real.sin β ≠ 0) :
    partW C.D 0 = 0 ∧ partW C.H 0 = 1 ∧ partW C.A 0 = 0 ∧ partW C.V 0 = 1 := by
  obtain ⟨k1,k2,k3,_⟩ := (chart_derivatives C).self_of_nhds
  simp only [Prod.fst_zero,Prod.snd_zero,add_zero, sub_zero,Real.sin_zero,neg_zero] at k1 k2 k3
  change partW C.D 0 * Real.sin β = 0 at k1
  change partW C.H 0 * Real.sin β = Real.sin β at k2
  change partW C.V 0 * Real.sin β = partW C.H 0 * Real.sin β at k3
  have hd := (mul_eq_zero.mp k1).resolve_right hβ
  have hh := (mul_left_inj' hβ).mp (k2.trans (one_mul _).symm)
  have hv := ((mul_left_inj' hβ).mp k3).trans hh
  refine ⟨hd,hh,?_,hv⟩
  have he : Tendsto (fun w:ℝ => ((0:ℝ),(0:ℝ),w)) (𝓝 0) (𝓝 (0:Vars)) := by change ContinuousAt _ 0; fun_prop
  have eq := (derivative_eqs C (t:=0) (s:=0)
    (he.eventually C.eqn)
    C.diag.self_of_nhds (C.smoothD.differentiableAt one_ne_zero) (C.smoothH.differentiableAt one_ne_zero)
    (C.smoothA.differentiableAt one_ne_zero) (C.smoothV.differentiableAt one_ne_zero)).2
  change partW C.A 0 • (I * cis 0) + partW C.V 0 • (I * cis (-β+0)) = partW C.H 0 • (I * cis (-β+0)) at eq
  simp [hh,hv] at eq
  exact eq

lemma ArcChart.closeW {β : ℝ} (C : ArcChart β) (hβ : Real.sin β ≠ 0) :
    ∀ᶠ p : Vars in 𝓝 0,
      |partW C.D p| < 1/10 ∧ |partW C.V p-1| < 1/10 ∧ |partW C.A p| < 1/10 := by
  obtain ⟨hd,_,ha,hv⟩ := C.derivatives_zero hβ
  have hgd := (contin_partW C.smoothD).abs.eventually_lt (g:=fun _ => (1:ℝ)/10) continuousAt_const (by simp [hd])
  have hgv := ((contin_partW C.smoothV).sub (continuousAt_const (y:=(1:ℝ)))).abs.eventually_lt (g:=fun _ => (1:ℝ)/10) continuousAt_const (by simp [hv])
  have hga := (contin_partW C.smoothA).abs.eventually_lt (g:=fun _ => (1:ℝ)/10) continuousAt_const (by simp [ha])
  exact hgd.and (hgv.and hga)

lemma ArcChart.signedS {β : ℝ} (C : ArcChart β) (hβ : sixty β) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 0, p.1 < p.2 →
      (0 < β → partS C.V (p.1,p.2,p.2) < 0) ∧ (β < 0 → 0 < partS C.V (p.1,p.2,p.2)) := by
  have hb : β ∈ Ioo (-(π / 2)) (π/2) := by rcases hβ with h|h <;> rw [h] <;> constructor <;> linarith [Real.pi_pos]
  let g : ℝ × ℝ → ℝ := fun p => β+p.1-p.2
  have hg : ContinuousAt g 0 := by dsimp only [g]; fun_prop
  have hg0 : g 0 = β := by simp [g]
  have he := hg.eventually (isOpen_Ioo.mem_nhds (hg0 ▸ hb : g 0 ∈ _))
  have hc : ContinuousAt (fun p => Real.sin (g p)) 0 := Real.continuous_sin.continuousAt.comp hg
  have hb0 : Real.sin β ≠ 0 := sin_ne_of_sixty hβ
  have ha : ∀ᶠ p : ℝ×ℝ in 𝓝 0, (0 < Real.sin β → 0 < Real.sin (g p)) ∧ (Real.sin β < 0 → Real.sin (g p) < 0) := by
    rcases lt_or_gt_of_ne hb0 with h|h
    · filter_upwards [hc.eventually_lt continuousAt_const (by simpa only [hg0] using h)] with p hp; exact ⟨fun hbad=>(lt_asymm h hbad).elim,fun _=>hp⟩
    · filter_upwards [continuousAt_const.eventually_lt hc (by simpa only [hg0] using h)] with p hp; exact ⟨fun _=>hp,fun hbad=>(lt_asymm h hbad).elim⟩
  filter_upwards [chart_derivatives C,he,ha] with p h hgp hsign
  intro hts
  obtain ⟨_,k2,k3,k4⟩ := h
  have hs := Real.strictMonoOn_sin (Set.Ioo_subset_Icc_self hgp) (Set.Ioo_subset_Icc_self hb)
    (show g p < β by dsimp [g]; linarith)
  change _ * Real.sin (g p) = Real.sin β at k2
  change _ * Real.sin (g p) = _ * Real.sin β at k3
  let q := (p.1,p.2,p.2)
  constructor
  · intro hbp
    have hsp := Real.sin_pos_of_pos_of_lt_pi hbp (by linarith [hb.2,Real.pi_pos])
    have hgd := hsign.1 hsp
    have hl : 1 < partW C.H q := (mul_lt_mul_iff_left₀ hgd).mp (by simpa [k2,q] using hs : 1 * Real.sin (g p) < partW C.H q * Real.sin (g p))
    have : 1 < partW C.V q := (mul_lt_mul_iff_left₀ hgd).mp (by
      rw [one_mul, show partW C.V q * _ = _ from k3]; exact hs.trans (lt_mul_of_one_lt_left hsp hl))
    linarith
  · intro hbn
    have hsn : Real.sin β < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hbn (by linarith [hb.1,Real.pi_pos])
    have hgd := hsign.2 hsn
    have hl : partW C.H q < 1 := (mul_lt_mul_right_of_neg hgd).mp (by rw [one_mul,show partW C.H q * _ = _ from k2]; exact hs)
    have : partW C.V q < 1 := (mul_lt_mul_right_of_neg hgd).mp (by
      rw [one_mul,show partW C.V q * _ = _ from k3]; exact hs.trans (by simpa using (mul_lt_mul_of_neg_right hl hsn)))
    linarith

lemma ArcChart.bound_Aw {β : ℝ} (C : ArcChart β) (hβ : Real.sin β ≠ 0) :
    ∃ K : NNReal, ∀ᶠ p : Vars in 𝓝 0, |partW C.A p| ≤ (K:ℝ) * ‖p‖ := by
  have h : ContDiffAt ℝ 1 (partW C.A) 0 :=
    (C.smoothA₂.fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const
  obtain ⟨K,U,hU,hk⟩ := h.exists_lipschitzOnWith
  refine ⟨K,?_⟩
  filter_upwards [hU] with p hp
  simpa only [Real.dist_eq, (C.derivatives_zero hβ).2.2.1, sub_zero, dist_zero_right,Real.norm_eq_abs] using
      hk.dist_le_mul p hp 0 (mem_of_mem_nhds hU)

end HNRibbon
