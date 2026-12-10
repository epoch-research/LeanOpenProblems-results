import Submission.CircleReturn26

/-! Two-color shell centers are closed and discrete. -/

namespace HN.CirclePair
noncomputable section
open Complex Real Set Filter Topology

/-- A transverse unit incidence excludes the hue of an arc. -/
def ArcBlock (U : Set ℂ) : Prop := ∀ {p a : ℂ} {θ : ℝ}, 0 < ‖a‖ → ‖a‖ < 2 →
    ‖a-pt θ‖ = 1 → (∀ᶠ t : ℝ in 𝓝 θ, p + pt t ∈ closure U) → p+a ∉ closure U

/-- Centers with a shell covered by the two closed hue supports. -/
def centers (U V : Set ℂ) : Set ℂ := {p | ∀ θ : ℝ, p+pt θ ∈ closure U ∪ closure V}

theorem centers_symm (U V : Set ℂ) : centers U V = centers V U := by simp [centers,union_comm]

theorem centers_closed (U V : Set ℂ) : IsClosed (centers U V) := by
  change IsClosed {p:ℂ | ∀ θ : ℝ, p+pt θ ∈ closure U ∪ closure V}
  rw [ofPred_forall]; exact isClosed_iInter fun θ => (isClosed_closure.union isClosed_closure).preimage (continuous_id.add_const _)

def arc (U : Set ℂ) (p : ℂ) : Set ℝ := interior {θ | p+pt θ ∈ closure U}

def mark (U : Set ℂ) (p : ℂ) : Set ℝ := closure (arc U p)

theorem mark_le {U : Set ℂ} {p : ℂ} : mark U p ⊆ {θ | p+pt θ ∈ closure U} :=
  closure_minimal interior_subset (isClosed_closure.preimage (continuous_const.add pt_cont))

theorem swap_arc {U V : Set ℂ} {p q : ℂ} (hU : ArcBlock U) (hV : q ∈ centers U V)
    {r s : ℝ} (hr : r∈arc U p) (h₀ : 0<‖q+pt s-p‖) (h₂ : ‖q+pt s-p‖<2)
    (h₁ : ‖(q+pt s-p)-pt r‖=1) : s∈arc V q ∧ s∉mark U q := by
  have ha := hU (p := p) h₀ h₂ h₁ (mem_interior_iff_mem_nhds.mp hr)
  rw [add_sub_cancel] at ha
  refine ⟨mem_interior_iff_mem_nhds.mpr ?_, fun hm => ha (mark_le hm)⟩
  have hf : IsOpen {t | q + pt t ∉ closure U} := isClosed_closure.isOpen_compl.preimage (continuous_const.add pt_cont)
  filter_upwards [hf.mem_nhds ha] with t ht
  exact (hV t).resolve_left ht

theorem swap_b {U V : Set ℂ} {p q : ℂ} (hU : ArcBlock U) (hV : q∈centers U V)
    (h : ‖q-p‖<1) : MapsTo (b (q-p)) (arc U p) (arc V q) := by
  intro r hr
  let s := b (q-p) r
  have hident : q+pt s-p=(q-p)+pt s := by abel
  apply (swap_arc hU hV hr (s := s) ?_ ?_ ?_).1
  · rw [hident]; apply norm_pos_iff.mpr; intro hz
    have hh := congrArg norm (eq_neg_of_add_eq_zero_left hz); simp only [norm_neg,norm_pt] at hh; linarith
  · rw [hident]; exact (norm_add_le ..).trans_lt (by simp; linarith)
  · convert b_edge h r using 2; dsimp [s]; abel

theorem hex_edge (θ : ℝ) : ‖pt (θ+π/3)-pt θ‖=1 := by simpa using b_edge (d := 0) (by simp) θ

theorem swap_plus {U V : Set ℂ} {p : ℂ} (hU : ArcBlock U) (hp : p∈centers U V)
    {t : ℝ} (ht : t∈arc U p) : t+π/3∈arc V p ∧ t+π/3∉mark U p := by
  apply swap_arc hU hp ht
  · simp
  · simp
  · simpa only [add_sub_cancel_left] using hex_edge t

theorem swap_minus {U V : Set ℂ} {p : ℂ} (hU : ArcBlock U) (hp : p∈centers U V)
    {t : ℝ} (ht : t∈arc U p) : t-π/3∈arc V p := by
  apply (swap_arc hU hp ht (s := t-π/3) ?_ ?_ ?_).1
  · simp
  · simp
  · simp only [add_sub_cancel_left]; rw [norm_sub_rev]
    simpa only [sub_add_cancel] using hex_edge (t-π/3)

theorem mark_period {U V : Set ℂ} {p : ℂ} (hU : ArcBlock U) (hV : ArcBlock V) (hp : p ∈ centers U V)
    (t : ℝ) : t+π/3∈ mark U p ↔ t∈mark V p := by
  have h₁ : MapsTo (fun x:ℝ => x - π/3) (arc U p) (arc V p) := fun _ ht => swap_minus hU hp ht
  have h₂ : MapsTo (fun x:ℝ => x + π/3) (arc V p) (arc U p) := fun _ ht =>
    (swap_plus hV (centers_symm U V ▸ hp) ht).1
  exact ⟨fun h => by simpa only [mark,add_sub_cancel_right] using h₁.closure (by fun_prop) (x := t+π/3) h, fun h => h₂.closure (by fun_prop) (x := t) h⟩

theorem mark_seed {U V : Set ℂ} {p : ℂ} (hU : ArcBlock U) (hV : ArcBlock V) (hp : p∈centers U V) :
    ∃t∈mark U p,t∉mark V p := by
  suffices h : (arc V p).Nonempty by
    obtain ⟨t,ht⟩ := h
    have hh := swap_plus hV (centers_symm U V ▸ hp) ht
    exact ⟨_,subset_closure hh.1,hh.2⟩
  by_cases h : ∃t : ℝ, p+pt t ∉closure U
  · obtain ⟨t,ht⟩ := h; refine ⟨t,mem_interior_iff_mem_nhds.mpr ?_⟩
    have hf : IsOpen {s | p + pt s ∉ closure U} := isClosed_closure.isOpen_compl.preimage (continuous_const.add pt_cont)
    filter_upwards [hf.mem_nhds ht] with s hs
    exact (hp s).resolve_left hs
  · push Not at h
    have ht : 0∈arc U p := mem_interior_iff_mem_nhds.mpr <| Eventually.of_forall h
    exact ⟨_,(swap_plus hU hp ht).1⟩

theorem g_mark {U V : Set ℂ} {p q : ℂ} (hU : ArcBlock U) (hV : ArcBlock V)
    (hp : p∈centers U V) (hq : q∈centers U V) (h : ‖q-p‖<1) : MapsTo (g (q-p)) (mark U p) (mark U p) := by
  apply MapsTo.closure _ (g_continuous h)
  intro θ hθ
  have hs := swap_b hU hq h hθ
  have hs' := swap_b hV (centers_symm U V ▸ hp) ((norm_sub_rev p q) ▸ h) hs
  have h' := swap_minus hV (centers_symm U V ▸ hp) (swap_minus hU hp hs')
  unfold g; rw [show -(q-p)=p-q by abel]
  rwa [sub_sub, ← two_mul] at h'

/-- Strictly transverse circle geometry gives `ArcBlock`. The input is the closed-arc
sweeping lemma, stated with the oriented determinant in real coordinates. -/
theorem arcBlock_of_sweep {U : Set ℂ} (hNo : ∀ {p a v : ℂ}, ‖a-v‖=1 →
    a.re*v.im-a.im*v.re ≠ 0 → p+a ∈ closure U →
    (∀ᶠ s : ℝ in 𝓝 0, p + ((⟨Real.cos s, Real.sin s⟩ : ℂ) * v) ∈ closure U) → False) :
    ArcBlock U := by
  intro p a θ ha h2 he hv haU
  apply hNo he _ haU
  · have hf : Tendsto (fun s : ℝ => s+θ) (𝓝 0) (𝓝 θ) := by
      have h : Tendsto (fun s : ℝ => s+θ) (𝓝 0) (𝓝 (0+θ)) :=
        (continuousAt_id.add (continuousAt_const (y:=θ))).tendsto
      rw [zero_add] at h; exact h
    filter_upwards [hf.eventually hv] with s hs
    simpa only [pt_add,show pt s=⟨Real.cos s,Real.sin s⟩ from Complex.ext (pt_re s) (pt_im s)] using hs
  · intro hcol
    let v := pt θ
    let c := a*star v
    have hc : c = (c.re : ℂ) := by apply Complex.ext <;> simp [c,Complex.mul_im]; change _ at hcol; dsimp [v]; linarith
    have ha' : a = ↑c.re*v := by rw [← hc]; dsimp [c]; rw [mul_assoc, Complex.conj_mul']; simp [v]
    have heq : |c.re-1|=1 := calc
      |c.re-1| = ‖((c.re:ℂ)-1)*v‖ := by
        rw [norm_mul,show (c.re:ℂ)-1=((c.re-1:ℝ):ℂ) by norm_cast]
        rw [Complex.norm_real, Real.norm_eq_abs,show ‖v‖=1 from norm_pt θ, mul_one]
      _ = ‖a-v‖ := by rw [ha']; congr 1; ring
      _ = 1 := he
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).1 heq with h | h
    · have hr : c.re=2 := by linarith
      rw [ha',hr] at h2; simpa [v] using h2
    · have hr : c.re=0 := by linarith
      rw [ha',hr] at ha; simpa using ha

/-- Statement of the one-dimensional alternating fixed-interval lemma. -/
def FixedInterval : Prop := ∀ {P Q : Set ℝ} {a : ℝ}, IsClosed P → IsClosed Q → a∈P → a∉Q →
    (∀ t, t+π/3∈P ↔ t∈Q) → (∀ t, t+π/3∈Q ↔ t∈P) →
    ∃ δ>0, ∀ f : ℝ→ℝ, ContinuousOn f (Icc a (a+5*(π/3))) → MapsTo f P P → MapsTo f Q Q →
    (∀ t∈Icc a (a+5*(π/3)), |f t-t|≤δ) →
    ∃ t u v, f t=t ∧ f u=u ∧ f v=v ∧
      Circle.exp t≠Circle.exp u ∧ Circle.exp t≠Circle.exp v ∧ Circle.exp u≠Circle.exp v

/-- A center whose unit circle is covered by two closed hue supports is isolated
among all centers with these same supports. -/
theorem centers_discrete {U V : Set ℂ} (hfix : FixedInterval) (hU : ArcBlock U) (hV : ArcBlock V) :
    IsDiscrete (centers U V) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro p hp
  obtain ⟨a,ha,hb⟩ := mark_seed hU hV hp
  obtain ⟨δ,hδ,HF⟩ := hfix isClosed_closure isClosed_closure ha hb (mark_period hU hV hp)
      (mark_period hV hU (centers_symm U V ▸ hp))
  have ht : Tendsto (fun q:ℂ => q-p) (𝓝 p) (𝓝 0) := by
    have h : Tendsto (fun q : ℂ => q-p) (𝓝 p) (𝓝 (p-p)) :=
      (continuousAt_id.sub (continuousAt_const (y:=p))).tendsto
    rw [sub_self] at h; exact h
  have hsmall := ht.eventually (g_close (K := Icc a (a+5*(π/3))) isCompact_Icc hδ)
  have hlt : ∀ᶠ q : ℂ in 𝓝 p, ‖q-p‖<1 := ht.eventually (continuousAt_id.norm.eventually_lt (g:=fun _=>1) continuousAt_const (by simp))
  have hball : ∀ᶠ q in 𝓝 p, q∈centers U V → q=p := by
    filter_upwards [hsmall,hlt] with q hq hq₁
    intro hqc
    by_contra hne
    obtain ⟨t,u,v,h₀,h₁,h₂,htu,htv,huv⟩ := HF (g (q-p)) (g_continuous hq₁).continuousOn
      (g_mark hU hV hp hqc hq₁) (g_mark hV hU (centers_symm U V ▸ hp) (centers_symm U V ▸ hqc) hq₁) hq
    rcases three_fixed_exp hq₁ (sub_ne_zero.mpr hne) h₀ h₁ h₂ with h | h | h
    · exact htu h
    · exact htv h
    · exact huv h
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hball
  refine ⟨Metric.ball p ε,Metric.isOpen_ball,Subset.antisymm ?_ ?_⟩
  · rintro q ⟨hq,hc⟩; exact he hq hc
  · simpa only [singleton_subset_iff] using (show p∈Metric.ball p ε∩centers U V from ⟨Metric.mem_ball_self hε,hp⟩)

theorem centers_finite {U V K : Set ℂ} (hfix : FixedInterval) (hU : ArcBlock U) (hV : ArcBlock V)
    (hK : Bornology.IsBounded K) : (K∩centers U V).Finite :=
  Metric.finite_isBounded_inter_isClosed (centers_discrete hfix hU hV) hK (centers_closed U V)

end
end HN.CirclePair
