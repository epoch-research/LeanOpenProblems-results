import Mathlib

/-! Rotational trace masks for unit-avoiding open subsets of the complex plane. -/

namespace Erdos508.ShellTrans
open Set Filter Topology Complex

/-- Unit complex number of argument `t`. -/
noncomputable def rot (t : ℝ) : ℂ := ⟨Real.cos t, Real.sin t⟩

@[continuity, fun_prop] theorem continuous_rot : Continuous rot := by
  have hr : rot = fun t : ℝ => (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    funext t; exact (Complex.re_add_im _).symm
  rw [hr]; fun_prop

@[simp] theorem rot_zero : rot 0 = 1 := by apply Complex.ext <;> simp [rot]

@[simp] theorem norm_rot (t : ℝ) : ‖rot t‖ = 1 := by
  have h : ‖rot t‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simpa [rot, ← sq, add_comm] using Real.sin_sq_add_cos_sq t
  nlinarith [norm_nonneg (rot t)]

theorem rot_add (t s : ℝ) : rot (t+s) = rot t * rot s := by
  apply Complex.ext <;> simp [rot, Real.cos_add, Real.sin_add, mul_comm, add_comm]

/-- Oriented real area form on complex vectors. -/
def det (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

theorem det_rot (t : ℝ) (a b : ℂ) : det (rot t * a) (rot t * b) = det a b := by
  simp only [rot, det, Complex.mul_re, Complex.mul_im]
  linear_combination (a.re * b.im - a.im * b.re) * Real.sin_sq_add_cos_sq t

/-- An open unit-avoiding color is unit-separated even from its closure. -/
theorem unit_sep_closure {U : Set ℂ} (hU : IsOpen U)
    (havoid : ∀ {a b : ℂ}, a ∈ U → b ∈ U → dist a b ≠ 1)
    {a b : ℂ} (ha : a ∈ U) (hb : b ∈ closure U) : dist a b ≠ 1 := by
  intro h
  have hc : Tendsto (fun y : ℂ => y + (a-b)) (𝓝 b) (𝓝 a) := by
    have hh : Tendsto (fun y : ℂ => y + (a-b)) (𝓝 b) (𝓝 (b+(a-b))) :=
      continuousAt_id.add continuousAt_const
    simpa only [add_sub_cancel] using hh
  obtain ⟨b',hb',ha'⟩ := ((mem_closure_iff_frequently.mp hb).and_eventually
    (hc (hU.mem_nhds ha))).exists
  apply havoid ha' hb'
  simpa only [Complex.dist_eq, add_sub_cancel_left] using h

/-- The analogous separation holds between the regular open envelope and the closure. -/
theorem unit_sep_interior_closure {U : Set ℂ} (hU : IsOpen U)
    (havoid : ∀ {a b : ℂ}, a ∈ U → b ∈ U → dist a b ≠ 1)
    {a b : ℂ} (ha : a ∈ interior (closure U)) (hb : b ∈ closure U) : dist a b ≠ 1 := by
  intro h
  have hc : Tendsto (fun y : ℂ => y + (a-b)) (𝓝 b) (𝓝 a) := by
    have hh : Tendsto (fun y : ℂ => y + (a-b)) (𝓝 b) (𝓝 (b+(a-b))) :=
      continuousAt_id.add continuousAt_const
    simpa only [add_sub_cancel] using hh
  obtain ⟨b',hb',ha'⟩ := ((mem_closure_iff_frequently.mp hb).and_eventually
    (hc (mem_interior_iff_mem_nhds.mp ha))).exists
  apply unit_sep_closure hU havoid hb' ha'
  rw [dist_comm]
  simpa only [Complex.dist_eq, add_sub_cancel_left] using h

private theorem normSq_rot_sub_deriv (a b : ℂ) :
    HasDerivAt (fun t : ℝ => Complex.normSq (a - rot t * b)) (2 * det a b) 0 := by
  let d := (a.re*b.re + a.im*b.im)
  have eqn : (fun t : ℝ => Complex.normSq (a - rot t * b)) =
      fun t : ℝ => Complex.normSq (a-b) + (2*d)*(1-Real.cos t) + (2*det a b)*Real.sin t := by
    funext t
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, rot, d, det]
    linear_combination (b.re*b.re+b.im*b.im) * Real.sin_sq_add_cos_sq t
  rw [eqn]
  convert ((hasDerivAt_const (x:=(0:ℝ)) (c:=Complex.normSq (a-b))).add
    (((hasDerivAt_const (x:=(0:ℝ)) (c:=(1:ℝ))).sub (Real.hasDerivAt_cos 0)).const_mul (2*d))).add
    ((Real.hasDerivAt_sin 0).const_mul (2*det a b)) using 1 <;> first | rfl | norm_num

/-- A stable closed-color arc around `p+b` excludes that color even from the closure at
`p+a` on a transverse unit chord. No boundary regularity of the color is required. -/
theorem no_transverse_same {U : Set ℂ} (hU : IsOpen U)
    (havoid : ∀ {a b : ℂ}, a ∈ U → b ∈ U → dist a b ≠ 1)
    {p a b : ℂ} (he : ‖a-b‖ = 1) (ht : det a b ≠ 0)
    (ha : p+a ∈ closure U) (hb : ∀ᶠ s : ℝ in 𝓝 0, p + rot s * b ∈ closure U) : False := by
  let f : ℂ → ℝ → ℝ := fun z t => Complex.normSq (z - (p + rot t * b))
  have h0 : f (p+a) 0 = 1 := by simpa [f, Complex.normSq_eq_norm_sq, he]
  have hder : deriv (f (p+a)) 0 ≠ 0 := by
    have hf : f (p+a) = fun t : ℝ => Complex.normSq (a - rot t * b) := by
      funext t; simp [f]
    rw [hf, (normSq_rot_sub_deriv a b).deriv]; exact mul_ne_zero (by norm_num) ht
  have fl : ∃ᶠ t : ℝ in 𝓝 0, f (p+a) t < 1 := by
    by_contra h; apply hder
    have hl : IsLocalMin (f (p+a)) 0 := by
      rw [Filter.not_frequently] at h
      filter_upwards [h] with t ht'
      simpa [h0] using le_of_not_gt ht'
    exact hl.deriv_eq_zero
  have fg : ∃ᶠ t : ℝ in 𝓝 0, 1 < f (p+a) t := by
    by_contra h; apply hder
    have hl : IsLocalMax (f (p+a)) 0 := by
      rw [Filter.not_frequently] at h
      filter_upwards [h] with t ht'
      simpa [h0] using le_of_not_gt ht'
    exact hl.deriv_eq_zero
  obtain ⟨ε, hε, hbε⟩ := Metric.mem_nhds_iff.mp hb
  have hn : Ioo (-ε) ε ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (by linarith) hε
  obtain ⟨tl, hl, htl⟩ := (fl.and_eventually hn).exists
  obtain ⟨tg, hg, htg⟩ := (fg.and_eventually hn).exists
  have hcl (t : ℝ) : Continuous (fun z => f z t) := by unfold f; fun_prop
  have hct (z : ℂ) : Continuous (f z) := by unfold f; fun_prop
  have hh := mem_closure_iff_frequently.mp ha
  have hel : ∀ᶠ z in 𝓝 (p+a), f z tl < 1 := (isOpen_lt (hcl tl) continuous_const).mem_nhds hl
  have heg : ∀ᶠ z in 𝓝 (p+a), 1 < f z tg := (isOpen_lt continuous_const (hcl tg)).mem_nhds hg
  obtain ⟨a', hUa, hla, hga⟩ := (hh.and_eventually (hel.and heg)).exists
  obtain ⟨t, htε, hft⟩ := isPreconnected_Ioo.intermediate_value₂ htl htg
    (hct a').continuousOn continuous_const.continuousOn hla.le hga.le
  have ha0 : p+rot t*b ∈ closure U := hbε <| by simpa [Real.dist_eq, abs_lt] using htε
  apply unit_sep_closure hU havoid hUa ha0
  rw [Complex.dist_eq]
  change Complex.normSq (a' - (p+rot t*b)) = 1 at hft
  rw [Complex.normSq_eq_norm_sq] at hft
  nlinarith [norm_nonneg (a' - (p+rot t*b))]

/-- For arbitrary finite (even countable) lists of template vertices and colors, a dense
set of all rotations is locally constant on every rotated closed-color trace. -/
theorem generic_trace {ι κ : Type*} [Countable ι] [Countable κ]
    (F : κ → Set ℂ) (hF : ∀ i, IsClosed (F i)) (p : ℂ) (z : ι → ℂ) :
    Dense {θ : ℝ | ∀ v i, ∀ᶠ s : ℝ in 𝓝 θ,
      (p + rot s * z v ∈ F i) ↔ (p + rot θ * z v ∈ F i)} := by
  let S : ι × κ → Set ℝ := fun (v,i) => {s | p + rot s * z v ∈ F i}
  have hS (k : ι × κ) : IsClosed (S k) := by
    exact (hF k.2).preimage (continuous_const.add (continuous_rot.mul_const (z k.1)))
  have hD : Dense (⋂ k : ι × κ, (frontier (S k))ᶜ) := by
    apply dense_iInter_of_isOpen (fun k => isClosed_frontier.isOpen_compl)
    intro k
    rw [dense_iff_closure_eq, closure_compl, interior_frontier (hS k), compl_empty]
  apply hD.mono
  intro θ hθ v i
  have hv := mem_iInter.mp hθ (v,i)
  rw [compl_frontier_eq_union_interior] at hv
  rcases hv with h | h
  · have he := mem_interior_iff_mem_nhds.mp h
    filter_upwards [he] with s hs
    exact iff_of_true hs (show θ ∈ S (v,i) from interior_subset h)
  · have he := mem_interior_iff_mem_nhds.mp h
    filter_upwards [he] with s hs
    exact iff_of_false hs (show θ ∉ S (v,i) from interior_subset h)

section FinitePalette
variable {κ ι : Type*} [Fintype κ]

/-- The closure palette at a point. -/
noncomputable def mask (U : κ → Set ℂ) (x : ℂ) : Finset κ := by
  classical exact Finset.univ.filter (fun i => x ∈ closure (U i))

@[simp] theorem mem_mask {U : κ → Set ℂ} {x : ℂ} {i : κ} :
    i ∈ mask U x ↔ x ∈ closure (U i) := by classical simp [mask]

theorem mask_nonempty (U : κ → Set ℂ) (hD : Dense (⋃ i, U i)) (x : ℂ) :
    (mask U x).Nonempty := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp (closure_iUnion_of_finite U ▸ hD x)
  exact ⟨i, mem_mask.mpr hi⟩

/-- Upper semicontinuity of all closure palettes. -/
theorem eventually_submask (U : κ → Set ℂ) (x : ℂ) :
    ∀ᶠ y in 𝓝 x, mask U y ⊆ mask U x := by
  classical
  apply eventually_all.mpr
  intro i
  by_cases hx : x ∈ closure (U i)
  · exact Filter.Eventually.of_forall fun _ _ => mem_mask.mpr hx
  · have h : ∀ᶠ y in 𝓝 x, y ∉ closure (U i) := isClosed_closure.isOpen_compl.mem_nhds hx
    exact h.mono fun y hy hy' => False.elim (hy (mem_mask.mp hy'))

/-- If every label meets the root in its closure, the closure palette on the unit sphere
about that root has at least two colors (even without angular genericity). -/
theorem mask_two_on_sphere (U : κ → Set ℂ) (hU : ∀ i, IsOpen (U i))
    (hD : Dense (⋃ i, U i))
    (havoid : ∀ i, ∀ {a b : ℂ}, a ∈ U i → b ∈ U i → dist a b ≠ 1)
    {p q : ℂ} (hp : ∀ i, p ∈ closure (U i)) (he : dist q p = 1) :
    2 ≤ (mask U q).card := by
  classical
  by_contra! h
  obtain ⟨i,hi⟩ := mask_nonempty U hD q
  have hq : q ∈ interior (closure (U i)) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [eventually_submask U q] with y hy
    obtain ⟨j,hj⟩ := mask_nonempty U hD y
    have hji : j = i := Finset.card_le_one.mp (by omega : (mask U q).card ≤ 1) j (hy hj) i hi
    exact hji ▸ mem_mask.mp hj
  exact unit_sep_interior_closure (hU i) (havoid i) hq (hp i) he

/-- All ordinary vertices can be given consistent proper single labels from their
closure masks, e.g. after a common translation into the dense open core. -/
theorem template_singletons [Finite ι] (U : κ → Set ℂ) (hU : ∀ i, IsOpen (U i))
    (hD : Dense (⋃ i, U i))
    (havoid : ∀ i, ∀ {a b : ℂ}, a ∈ U i → b ∈ U i → dist a b ≠ 1)
    (x : ι → ℂ) : ∃ c : ι → κ, (∀ v, c v ∈ mask U (x v)) ∧
        ∀ v w, dist (x v) (x w) = 1 → c v ≠ c w := by
  classical
  let D (v : ι) := (fun d : ℂ => d + x v) ⁻¹' ⋃ i, U i
  have h1 (v : ι) : Dense (D v) := hD.preimage (Homeomorph.addRight (x v)).isOpenMap
  have h2 (v : ι) : IsOpen (D v) := (isOpen_iUnion hU).preimage (continuous_id.add continuous_const)
  have hh := (dense_iInter_of_isOpen h2 h1) (0:ℂ)
  have h3 : ∀ᶠ d : ℂ in 𝓝 0, ∀ v, mask U (d + x v) ⊆ mask U (x v) := by
    apply eventually_all.mpr
    intro v
    have hc : Tendsto (fun d : ℂ => d + x v) (𝓝 0) (𝓝 (x v)) := by
      simpa using (tendsto_id (x:=𝓝 (0:ℂ))).add (tendsto_const_nhds (x:=x v))
    exact hc.eventually (eventually_submask U _)
  obtain ⟨d,hD',hd⟩ := ((mem_closure_iff_frequently.mp hh).and_eventually h3).exists
  choose c hc using fun v => mem_iUnion.mp (mem_iInter.mp hD' v)
  refine ⟨c, fun v => hd v (mem_mask.mpr (subset_closure (hc v))), ?_⟩
  intro v w he h
  apply havoid (c w) (h ▸ hc v) (hc w)
  simpa using he

/-- Main mask extractor. The `lab` values color all edges including possible radial unit
edges. The possibly larger masks are pairwise disjoint along every transverse unit edge,
and all unit-neighbor vertices have at least two mask colors if the root meets every hue. -/
theorem exists_template_masks [Finite ι] (U : κ → Set ℂ) (hU : ∀ i, IsOpen (U i))
    (hD : Dense (⋃ i, U i))
    (havoid : ∀ i, ∀ {a b : ℂ}, a ∈ U i → b ∈ U i → dist a b ≠ 1)
    (p : ℂ) (hp : ∀ i, p ∈ closure (U i)) (z : ι → ℂ) :
    ∃ (M : ι → Finset κ) (lab : ι → κ),
      (∀ v, lab v ∈ M v) ∧
      (∀ v, ‖z v‖ = 1 → 2 ≤ (M v).card) ∧
      (∀ v w, ‖z v-z w‖=1 → lab v ≠ lab w) ∧
      (∀ v w, ‖z v-z w‖=1 → det (z v) (z w) ≠ 0 → Disjoint (M v) (M w)) := by
  classical
  obtain ⟨θ,hθ⟩ := (generic_trace (fun i => closure (U i)) (fun _ => isClosed_closure) p z).nonempty
  let x := fun v => p + rot θ * z v
  obtain ⟨c,hc,hc'⟩ := template_singletons U hU hD havoid x
  have hd (v w : ι) : dist (x v) (x w) = ‖z v-z w‖ := by
    simp [x, Complex.dist_eq, ← mul_sub]
  refine ⟨mask U ∘ x, c, hc, ?_, fun v w h => hc' v w ((hd v w).trans h), ?_⟩
  · intro v hv
    apply mask_two_on_sphere U hU hD havoid hp
    simpa [x, Complex.dist_eq] using hv
  · intro v w he ht
    apply Finset.disjoint_left.mpr
    intro i hiv hiw
    have hh : ∀ᶠ t : ℝ in 𝓝 θ, p + rot t * z w ∈ closure (U i) :=
      (hθ w i).mono fun t h => h.mpr (mem_mask.mp hiw)
    apply no_transverse_same (hU i) (havoid i)
      (a:=rot θ * z v) (b:=rot θ * z w) (p:=p) (by simpa [← mul_sub] using he)
      (by simpa only [det_rot] using ht) (mem_mask.mp hiv)
    have ha : Tendsto (fun s : ℝ => s+θ) (𝓝 0) (𝓝 θ) := by
      simpa using (tendsto_id (x:=𝓝 (0:ℝ))).add (tendsto_const_nhds (x:=θ))
    filter_upwards [ha.eventually hh] with t h
    simpa [rot_add, mul_assoc] using h

end FinitePalette
end Erdos508.ShellTrans

namespace Erdos508.ShellTrans
open Set Filter Topology Complex

theorem rot_eq_exp (t : ℝ) : rot t = Complex.exp (t * Complex.I) := by
  apply Complex.ext <;> simp [rot, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- Unit chords to/from the unit circle with other endpoint of radius strictly between
zero and two cannot be radial. -/
theorem det_ne_zero_of_chord {a b : ℂ} (he : ‖a-b‖=1) (hb : ‖b‖=1)
    (h0 : 0<‖a‖) (h2 : ‖a‖<2) : det a b ≠ 0 := by
  intro h
  let dot := a.re*b.re+a.im*b.im
  have e : Complex.normSq (a-b) = 1 := by simp [Complex.normSq_eq_norm_sq, he]
  have B : Complex.normSq b = 1 := by simp [Complex.normSq_eq_norm_sq, hb]
  have hd : 2 * dot = Complex.normSq a := by
    dsimp [dot]; simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at *; linarith
  have L : dot^2+(det a b)^2=Complex.normSq a*Complex.normSq b := by
    simp only [dot, det, Complex.normSq_apply]; ring
  rw [h, B, zero_pow (by decide : 2 ≠ 0), add_zero, mul_one] at L
  have r := Complex.normSq_eq_norm_sq a
  have hpos : 0<Complex.normSq a := by rw [r]; positivity
  have hlt : Complex.normSq a < 4 := by rw [r]; nlinarith
  nlinarith [mul_pos hpos (sub_pos.mpr hlt)]

/-- A single generic unit rotation protects all transverse equal-length contacts
in a prescribed finite template (also valid for countably many sites). -/
theorem exists_good_rotation {κ ι : Type*} [Fintype κ] [Countable ι] (U : κ → Set ℂ)
    (hU : ∀ i, IsOpen (U i))
    (havoid : ∀ i, ∀ {a b : ℂ}, a ∈ U i → b ∈ U i → dist a b ≠ 1)
    (p : ℂ) (z : ι → ℂ) : ∃ r : ℂ, ‖r‖=1 ∧
       ∀ v w, ‖z v-z w‖=1 → det (z v) (z w) ≠ 0 →
       Disjoint (mask U (p+r*z v)) (mask U (p+r*z w)) := by
  classical
  obtain ⟨θ,hθ⟩ := (generic_trace (fun i => closure (U i)) (fun _ => isClosed_closure) p z).nonempty
  refine ⟨rot θ,norm_rot _,?_⟩
  intro v w he ht
  apply Finset.disjoint_left.mpr
  intro i hiv hiw
  have hh : ∀ᶠ t : ℝ in 𝓝 θ, p + rot t * z w ∈ closure (U i) :=
    (hθ w i).mono fun t h => h.mpr (mem_mask.mp hiw)
  apply no_transverse_same (hU i) (havoid i)
    (a:=rot θ * z v) (b:=rot θ * z w) (p:=p) (by simpa [← mul_sub] using he)
    (by simpa only [det_rot] using ht) (mem_mask.mp hiv)
  have ha : Tendsto (fun s : ℝ => s+θ) (𝓝 0) (𝓝 θ) := by
    simpa using (tendsto_id (x:=𝓝 (0:ℝ))).add (tendsto_const_nhds (x:=θ))
  filter_upwards [ha.eventually hh] with t h
  simpa [rot_add, mul_assoc] using h

end Erdos508.ShellTrans

namespace HN
open Set Erdos508.ShellTrans

/-- Shared dense-open coloring API: masks on all sites in a finite template. -/
theorem rotated_template_masks {ι : Type*} [Finite ι]
    (U : Fin 5 → Set ℂ) (hO : ∀ i, IsOpen (U i)) (hD : Dense (⋃ i,U i))
    (c : ℂ → Fin 5) (hc : ∀ x y : ℂ, ‖x-y‖=1 → c x ≠ c y)
    (hcU : ∀ i x, x∈U i → c x=i) (p : ℂ) (hp : ∀ i, p∈closure (U i))
    (z : ι → ℂ) : ∃ (M : ι → Finset (Fin 5)) (lab : ι → Fin 5),
      (∀ v, lab v ∈ M v) ∧
      (∀ v, ‖z v‖ = 1 → 2 ≤ (M v).card) ∧
      (∀ v w, ‖z v-z w‖=1 → lab v ≠ lab w) ∧
      (∀ v w, ‖z v-z w‖=1 → det (z v) (z w) ≠ 0 → Disjoint (M v) (M w)) := by
  refine exists_template_masks U hO hD ?_ p hp z
  intro i a b ha hb hab
  exact hc a b (by simpa only [Complex.dist_eq] using hab) ((hcU i a ha).trans (hcU i b hb).symm)

end HN
