import Submission.HNTemp.RibbonWings
import Submission.HNMaskBoundary

/-! # Continuous tuning on a secondary gap

The signed derivative is used only for strict monotonicity. After the upper endpoint
of the tuning interval has been fixed, compactness preserves its strict crossing
when the two sampling phases vary. Thus no explicit uniform inverse-derivative
constant, nor any lower bound on the width of a secondary gap, is required.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace HNRibbon

/-- Compact parameter root selection. Continuity of the unique root follows by
projecting the compact pieces of its graph above closed sets. -/
theorem compact_root_selector {J : Set ℝ} (hJ : IsCompact J) {a b y : ℝ}
    (hab : a ≤ b) {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (J ×ˢ Icc a b))
    (hmono : ∀ t ∈ J, StrictMonoOn (fun s => F (t,s)) (Icc a b))
    (hcross : ∀ t ∈ J, F (t,a) < y ∧ y < F (t,b)) :
    ∃ σ : ℝ → ℝ, ContinuousOn σ J ∧ ∀ t ∈ J, σ t ∈ Ioo a b ∧ F (t,σ t) = y := by
  classical
  have hroot (t : ℝ) (ht : t ∈ J) : ∃ s ∈ Ioo a b, F (t,s) = y := by
    have hc : ContinuousOn (fun s => F (t,s)) (Icc a b) :=
      hF.comp (f := fun s : ℝ => (t,s)) (by fun_prop) fun _ hs => ⟨ht, hs⟩
    exact intermediate_value_Ioo hab hc (hcross t ht)
  choose! σ hm he using hroot
  refine ⟨σ, ?_, fun t ht => ⟨hm t ht, he t ht⟩⟩
  let G := (J ×ˢ Icc a b) ∩ F ⁻¹' {y}
  have hcG : IsCompact G := (hJ.prod isCompact_Icc).of_isClosed_subset
    (hF.preimage_isClosed_of_isClosed (hJ.isClosed.prod isClosed_Icc) isClosed_singleton)
    inter_subset_left
  rw [continuousOn_iff_isClosed]
  intro K hK
  let T := G ∩ Prod.snd ⁻¹' K
  have hT : IsCompact T := hcG.inter_right (hK.preimage continuous_snd)
  refine ⟨Prod.fst '' T, (hT.image continuous_fst).isClosed, ?_⟩
  ext t
  constructor
  · rintro ⟨hk, ht⟩
    exact ⟨⟨(t, σ t), ⟨⟨⟨ht, Ioo_subset_Icc_self (hm t ht)⟩, he t ht⟩, hk⟩, rfl⟩, ht⟩
  · rintro ⟨⟨⟨t',s⟩, ⟨⟨⟨_, hs⟩, hy⟩, hk⟩, rfl⟩, ht⟩
    have hx : σ t' = s := (hmono t' ht).injOn (Ioo_subset_Icc_self (hm t' ht)) hs
      ((he t' ht).trans (show F (t',s) = y from hy).symm)
    exact ⟨hx.symm ▸ hk, ht⟩

/-- Fatten a compact parameter set in its two transverse coordinates. -/
private lemma compact_tube {J : Set ℝ} (hJ : IsCompact J) {S : ℝ} {Q : Vars → Prop}
    (h : ∀ t ∈ J, ∀ᶠ p : Vars in 𝓝 (t,S,S), Q p) :
    ∃ δ > (0 : ℝ), ∀ t ∈ J, ∀ s w, |s-S| ≤ δ → |w-S| ≤ δ → Q (t,s,w) := by
  let K := (fun t : ℝ => (t,S,S)) '' J
  have hc : IsCompact K := hJ.image (show Continuous (fun t : ℝ => (t,S,S)) by fun_prop)
  have hn : {p | Q p} ∈ 𝓝ˢ K := mem_nhdsSet_iff_forall.mpr (by
    rintro _ ⟨t, ht, rfl⟩; exact h t ht)
  obtain ⟨δ, hδ, hsub⟩ := (Metric.hasBasis_nhdsSet_cthickening hc).mem_iff.mp hn
  refine ⟨δ, hδ, fun t ht s w hs hw => hsub ?_⟩
  apply Metric.mem_cthickening_of_dist_le (t,s,w) (t,S,S) δ K ⟨_, ht, rfl⟩
  simpa only [Prod.dist_eq, dist_self, Real.dist_eq, max_le_iff] using
    And.intro hδ.le (And.intro hs hw)

private lemma left_point {P : Set ℝ} {S η : ℝ} (h : S ∈ closure (P ∩ Iio S)) (hη : 0 < η) :
    ∃ w ∈ P, w < S ∧ S-w < η := by
  obtain ⟨w, hw, hdist⟩ := Metric.mem_closure_iff.mp h η hη
  exact ⟨w, hw.1, hw.2, by simpa [Real.dist_eq, abs_of_pos (sub_pos.mpr (show w < S from hw.2))] using hdist⟩

/-- Choose the smaller of the two distances to the left endpoint *after* the
larger. `k` orients the `s`-derivative to be positive. -/
private lemma two_scales {P : Set ℝ} {S η k : ℝ} (h : S ∈ closure (P ∩ Iio S))
    (hη : 0 < η) (hk : k = 1 ∨ k = -1) :
    ∃ w ∈ P, ∃ z ∈ P, w < S ∧ S-w < η ∧ z < S ∧ S-z < η ∧
      (∀ x : ℝ, |x-w| ≤ (S-w)/10 → k*x < k*z) ∧ 4*(S-w) < 10*|z-w| := by
  rcases hk with rfl | rfl
  · obtain ⟨w, hwP, hw, hwη⟩ := left_point h hη
    obtain ⟨z, hzP, hz, hzη⟩ := left_point h (show 0 < (S-w)/4 by linarith)
    refine ⟨w, hwP, z, hzP, hw, hwη, hz, by linarith, ?_, ?_⟩
    · intro x hx; linarith [(abs_le.mp hx).2]
    · rw [abs_of_pos (by linarith : 0 < z-w)]; linarith
  · obtain ⟨z, hzP, hz, hzη⟩ := left_point h hη
    obtain ⟨w, hwP, hw, hwη⟩ := left_point h (show 0 < (S-z)/4 by linarith)
    refine ⟨w, hwP, z, hzP, hw, by linarith, hz, hzη, ?_, ?_⟩
    · intro x hx; linarith [(abs_le.mp hx).1]
    · rw [abs_of_neg (by linarith : z-w < 0)]; linarith

/-- The scalar mean value estimate in the `w` coordinate. -/
private lemma change_tenth {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : ∀ x ∈ Icc a b, HasDerivAt f (g x) x ∧ |g x| < 1/10) :
    |f a-f b| ≤ (b-a)/10 := by
  have he := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun x hx => (h x hx).1.differentiableAt)
    (fun x hx => show ‖deriv f x‖ ≤ (1:ℝ)/10 by
      rw [Real.norm_eq_abs, (h x hx).1.deriv]; exact (h x hx).2.le)
    (convex_Icc a b) (right_mem_Icc.mpr hab) (left_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hab)] at he
  linarith

/-- Local chart data needed at a point of the compact edge. Only the two
same-phase identities for `D` and `V` must hold in a neighborhood; the other
bounds and the identity for `A` are pointwise. -/
structure ArcChart.TuningAt {β : ℝ} (C : ArcChart β) (t S : ℝ) : Prop where
  smoothD : ContDiffAt ℝ 1 C.D (t,S,S)
  smoothV : ContDiffAt ℝ 1 C.V (t,S,S)
  contA : ContinuousAt C.A (t,S,S)
  diagA : C.A (t,S,S) = t
  diagDV : ∀ᶠ q : ℝ × ℝ in 𝓝 (t,S),
    C.D (q.1,q.2,q.2) = q.2 ∧ C.V (q.1,q.2,q.2) = q.2
  wD : |partW C.D (t,S,S)| < 1/10
  wV : |partW C.V (t,S,S)-1| < 1/10

private structure TubePoint {β : ℝ} (C : ArcChart β) (k ε : ℝ) (p : Vars) : Prop where
  dD : DifferentiableAt ℝ C.D p
  dV : DifferentiableAt ℝ C.V p
  pos : 0 < k * partS C.V p
  wD : |partW C.D p| < 1/10
  wV : |partW C.V p-1| < 1/10
  diagD : C.D (p.1,p.2.1,p.2.1) = p.2.1
  diagV : C.V (p.1,p.2.1,p.2.1) = p.2.1
  nearA : |C.A p-p.1| < ε

private lemma ArcChart.TuningAt.tubePoint {β t S k ε : ℝ} {C : ArcChart β}
    (h : C.TuningAt t S) (hε : 0 < ε) (hs : 0 < k * partS C.V (t,S,S)) :
    ∀ᶠ p : Vars in 𝓝 (t,S,S), TubePoint C k ε p := by
  have hpos := continuousAt_const.eventually_lt (continuousAt_const.mul (contin_partS h.smoothV)) hs
  have hd := (contin_partW h.smoothD).abs.eventually_lt (g := fun _ => (1:ℝ)/10)
    continuousAt_const h.wD
  have hv := ((contin_partW h.smoothV).sub (continuousAt_const (y := (1:ℝ)))).abs.eventually_lt
    (g := fun _ => (1:ℝ)/10) continuousAt_const h.wV
  have ha := (h.contA.sub (continuous_fst.continuousAt (x := (t,S,S)))).abs.eventually_lt
    (g := fun _ => ε) continuousAt_const (by simpa [h.diagA] using hε)
  have hp : ContinuousAt (fun p : Vars => (p.1,p.2.1)) (t,S,S) := by fun_prop
  filter_upwards [h.smoothD.eventually (by decide), h.smoothV.eventually (by decide),
    hpos, hd, hv, hp.tendsto.eventually h.diagDV, ha] with p hD hV hs hwd hwv hdiag hA
  exact ⟨hD.differentiableAt one_ne_zero, hV.differentiableAt one_ne_zero, hs, hwd, hwv,
    hdiag.1, hdiag.2, hA⟩

/-- Two-scale tuning at a left-accumulation point of `P`. The sign assumption
holds on the compact edge; it does not assert an a priori uniform derivative gap.
In particular one can use `J = Icc u v`, including a singleton interval. -/
theorem ArcChart.tune_secondary {β S : ℝ} (C : ArcChart β) {P J : Set ℝ}
    (hJ : IsCompact J) (hP : S ∈ closure (P ∩ Iio S))
    (hreg : ∀ t ∈ J, C.TuningAt t S)
    (hsign : (∀ t ∈ J, 0 < partS C.V (t,S,S)) ∨ (∀ t ∈ J, partS C.V (t,S,S) < 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ w ∈ P ∩ Iio S, ∃ vStar ∈ P ∩ Iio S, ∃ σ : ℝ → ℝ,
      ContinuousOn σ J ∧ |w-S| < ε ∧ |vStar-S| < ε ∧ ∀ t ∈ J,
      σ t ∈ Ioo S (S+ε) ∧ C.D (t,σ t,w) ∈ Ioo S (S+ε) ∧
      C.V (t,σ t,w) = vStar ∧ |C.A (t,σ t,w)-t| < ε := by
  -- Use an increasing function `k * V` in both orientations.
  obtain ⟨k, hk, hpos⟩ : ∃ k : ℝ, (k = 1 ∨ k = -1) ∧
      ∀ t ∈ J, 0 < k * partS C.V (t,S,S) := by
    rcases hsign with h | h
    · exact ⟨1, Or.inl rfl, fun t ht => by simpa using h t ht⟩
    · exact ⟨-1, Or.inr rfl, fun t ht => by simpa using h t ht⟩
  have hk0 : k ≠ 0 := by rcases hk with h|h <;> rw [h] <;> norm_num
  obtain ⟨δ, hδ, H⟩ := compact_tube hJ (fun t ht =>
    (hreg t ht).tubePoint hε (hpos t ht))
  let d := min δ (ε/4)
  have hd : 0 < d := lt_min hδ (by positivity)
  have hdδ : d ≤ δ := min_le_left ..
  have hdε : d ≤ ε/4 := min_le_right ..
  let B := Icc S (S+d)
  have hSd : S < S+d := lt_add_of_pos_right _ hd
  have hbase : S ∈ B := left_mem_Icc.mpr hSd.le
  have hend : S+d ∈ B := right_mem_Icc.mpr hSd.le
  have hB {s} (hs : s ∈ B) : |s-S| ≤ δ := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have mono (t) (ht : t ∈ J) (w) (hw : |w-S| ≤ δ) :
      StrictMonoOn (fun s => k*C.V (t,s,w)) B := by
    have hder (s) (hs : s ∈ B) : HasDerivAt (fun s => k*C.V (t,s,w))
        (k*partS C.V (t,s,w)) s :=
      (has_partS (H t ht s w (hB hs) hw).dV).const_mul k
    apply strictMonoOn_of_deriv_pos (convex_Icc S (S+d))
      (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
    intro s hs
    rw [(hder s (interior_subset hs)).deriv]
    exact (H t ht s w (hB (interior_subset hs)) hw).pos
  -- First fix the upper endpoint. Its strict crossing survives *both* new phases,
  -- uniformly on the compact parameter set.
  have up (t) (ht : t ∈ J) : ∀ᶠ p : Vars in 𝓝 (t,S,S),
      k*p.2.2 < k*C.V (p.1,S+d,p.2.1) := by
    have hlt := mono t ht S (hB hbase) hbase hend hSd
    change k*C.V (t,S,S) < k*C.V (t,S+d,S) at hlt
    rw [(H t ht S S (hB hbase) (hB hbase)).diagV] at hlt
    have hc := (H t ht (S+d) S (hB hend) (hB hbase)).dV.continuousAt
    have hc' : ContinuousAt (fun p : Vars => C.V (p.1,S+d,p.2.1)) (t,S,S) :=
      hc.comp (f := fun p : Vars => (p.1,S+d,p.2.1)) (by fun_prop)
    exact (show ContinuousAt (fun p : Vars => k*p.2.2) (t,S,S) by fun_prop).eventually_lt
      (continuousAt_const.mul hc') hlt
  obtain ⟨r, hr, Hup⟩ := compact_tube hJ up
  obtain ⟨w, hwP, z, hzP, hw, hwη, hz, hzη, hlo, hsep⟩ := two_scales hP (lt_min hr hd) hk
  obtain ⟨hwr, hwd⟩ := lt_min_iff.mp hwη
  obtain ⟨hzr, hzd⟩ := lt_min_iff.mp hzη
  have abw : |w-S| = S-w := by rw [abs_of_neg (sub_neg.mpr hw)]; ring
  have abz : |z-S| = S-z := by rw [abs_of_neg (sub_neg.mpr hz)]; ring
  have hwδ : |w-S| ≤ δ := abw ▸ hwd.le.trans hdδ
  -- Both estimates integrate in `w`, from the *exact* diagonal at the variable s.
  have west (t) (ht : t ∈ J) (s) (hs : s ∈ B) :
      |C.V (t,s,w)-w| ≤ (s-w)/10 ∧ |C.D (t,s,w)-s| ≤ (s-w)/10 := by
    have hws := hw.le.trans hs.1
    have Hx (x) (hx : x ∈ Icc w s) := H t ht s x (hB hs) (abs_le.mpr
      ⟨by linarith [hx.1], by linarith [hx.2, hs.2]⟩)
    have heV := change_tenth hws (f := fun x => C.V (t,s,x)-x)
      (g := fun x => partW C.V (t,s,x)-1) fun x hx =>
      ⟨(has_partW (Hx x hx).dV).sub (hasDerivAt_id x), (Hx x hx).wV⟩
    have heD := change_tenth hws (f := fun x => C.D (t,s,x))
      (g := fun x => partW C.D (t,s,x)) fun x hx =>
      ⟨has_partW (Hx x hx).dD, (Hx x hx).wD⟩
    simpa only [(H t ht s w (hB hs) hwδ).diagV, (H t ht s w (hB hs) hwδ).diagD,
      sub_self, sub_zero] using And.intro heV heD
  let F : ℝ × ℝ → ℝ := fun p => k*C.V (p.1,p.2,w)
  have hF : ContinuousOn F (J ×ˢ B) := by
    rintro ⟨t,s⟩ ⟨ht,hs⟩
    exact (continuousAt_const.mul ((H t ht s w (hB hs) hwδ).dV.continuousAt.comp
      (f := fun p : ℝ × ℝ => (p.1,p.2,w)) (by fun_prop))).continuousWithinAt
  obtain ⟨σ, hσ, hroots⟩ := compact_root_selector hJ hSd.le hF (fun t ht => mono t ht w hwδ)
    (y := k*z) fun t ht =>
      ⟨hlo _ (west t ht S hbase).1, Hup t ht w z (abw ▸ hwr.le) (abz ▸ hzr.le)⟩
  refine ⟨w, ⟨hwP,hw⟩, z, ⟨hzP,hz⟩, σ, hσ, by rw [abw]; linarith, by rw [abz]; linarith, ?_⟩
  intro t ht
  obtain ⟨hσs, he⟩ := hroots t ht
  have hs : σ t ∈ B := Ioo_subset_Icc_self hσs
  have he' : C.V (t,σ t,w) = z := mul_left_cancel₀ hk0 he
  obtain ⟨hv,hD⟩ := west t ht (σ t) hs
  rw [he'] at hv
  -- In either orientation, the separated sampling scales force this margin.
  have hmargin : 4*(S-w) < σ t-w := by linarith
  obtain ⟨hdlo, hdhi⟩ := abs_le.mp hD
  exact ⟨⟨hσs.1, by linarith [hσs.2]⟩, ⟨by linarith, by linarith [hσs.2]⟩,
    he', (H t ht _ _ (hB hs) hwδ).nearA⟩

/-- The unsigned local tuning hypotheses follow directly from the chart near zero. -/
lemma ArcChart.eventually_tuningAt {β : ℝ} (C : ArcChart β) (hβ : Real.sin β ≠ 0) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, C.TuningAt q.1 q.2 := by
  let i : ℝ × ℝ → Vars := fun q => (q.1,q.2,q.2)
  have hi : Tendsto i (𝓝 0) (𝓝 0) := by change ContinuousAt i 0; dsimp [i]; fun_prop
  filter_upwards [hi.eventually (C.smoothD.eventually (by decide)),
    hi.eventually (C.smoothV.eventually (by decide)), hi.eventually (C.smoothA.eventually (by decide)),
    hi.eventually (C.closeW hβ), C.diag.eventually_nhds] with q hd hv ha hw hdiag
  exact ⟨hd, hv, ha.continuousAt, hdiag.self_of_nhds.2.2.1,
    hdiag.mono (fun _ h => ⟨h.1, h.2.2.2⟩), hw.1, hw.2.1⟩

/-- Per-gap wing construction without a quadratic end cutoff. `L` is chosen
before `S` and the width `e`, and works for the entire open wide interval. -/
theorem nonisolated_wings {β : ℝ} (hβ : sixty β) {E : Set ℂ} {P M : Set ℝ}
    (adm : Admits E β P M) {L₀ : ℝ} (h₀ : 0 < L₀) (hP : Ioo (-L₀) 0 ⊆ P) :
    ∃ L > (0:ℝ), ∀ S ∈ Ioo 0 L, S ∈ closure (P ∩ Iio S) →
      (∃ e > (0:ℝ), Ioo S (S+e) ⊆ M) → ArcsNear (TriLocus E) (-L) 0 (arc β S) := by
  let C := arcChart hβ
  obtain ⟨r, hr, Hr⟩ := eventually_square ((C.eventually_tuningAt (sin_ne_of_sixty hβ)).and
    (C.signedS hβ))
  obtain ⟨R, hR, HR⟩ := eventually_cube C.eqn
  let L := min L₀ (min r (R/2))
  have hL : 0 < L := lt_min h₀ (lt_min hr (half_pos hR))
  have hL₀ : L ≤ L₀ := min_le_left ..
  have hLr : L ≤ r := (min_le_right ..).trans (min_le_left ..)
  have hLR : L ≤ R/2 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨L, hL, ?_⟩
  rintro S hS hcl ⟨e, he, hM⟩ u v hu _huv hv ε hε
  have ht0 {t} (ht : t ∈ Icc u v) := ht.2.trans_lt hv
  have habst {t} (ht : t ∈ Icc u v) : |t| < L := by
    rw [abs_of_neg (ht0 ht)]; linarith [ht.1]
  have habsS : |S| < L := by simpa only [abs_of_pos hS.1] using hS.2
  have H (t) (ht : t ∈ Icc u v) := Hr t S ((habst ht).trans_le hLr) (habsS.trans_le hLr)
  have hsign : (∀ t ∈ Icc u v, 0 < partS C.V (t,S,S)) ∨
      (∀ t ∈ Icc u v, partS C.V (t,S,S) < 0) := by
    have hn : β ≠ 0 := fun h => sin_ne_of_sixty hβ (by rw [h, Real.sin_zero])
    rcases lt_or_gt_of_ne hn with hb | hb
    · exact Or.inl fun t ht => ((H t ht).2 ((ht0 ht).trans hS.1)).2 hb
    · exact Or.inr fun t ht => ((H t ht).2 ((ht0 ht).trans hS.1)).1 hb
  -- The `cis (β+t)` summand is unchanged, so a single scalar tolerance works for closeness.
  have hcis := (smooth_cis (n := 1)).continuous
  have hc : ContinuousAt (fun s : ℝ => cis (-β+s)) S :=
    (hcis.comp (continuous_const.add continuous_id)).continuousAt
  obtain ⟨ρ, hρ, hdρ⟩ := Metric.continuousAt_iff.mp hc ε hε
  obtain ⟨η, hη, hbounds⟩ := exists_between (lt_min he (lt_min hρ (lt_min
    (show 0 < L₀+u by linarith) (lt_min (neg_pos.mpr hv) (half_pos hR)))))
  obtain ⟨ηe, ηρ, ηu, ηv, ηR⟩ := (by simpa only [lt_min_iff] using hbounds :
    η < e ∧ η < ρ ∧ η < L₀+u ∧ η < -v ∧ η < R/2)
  obtain ⟨w, hw, z, hz, σ, hσ, hwη, _, hcurve⟩ := C.tune_secondary isCompact_Icc hcl
    (fun t ht => (H t ht).1) hsign η hη
  refine ⟨fun t => arc β (σ t) t, ?_, ?_⟩
  · exact (hcis.comp (continuous_const.add continuous_id)).continuousOn.add
      (hcis.comp_continuousOn (continuousOn_const.add hσ))
  intro t ht
  obtain ⟨hs, hd, heq, ha⟩ := hcurve t ht
  have htP := hP (show t ∈ Ioo (-L₀) 0 from ⟨by linarith [ht.1], ht0 ht⟩)
  have hA := abs_lt.mp ha
  have hAP := hP (show C.A (t,σ t,w) ∈ Ioo (-L₀) 0 from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hsw : |w| < R := abs_lt.mpr ⟨by linarith [(abs_lt.mp hwη).1, hS.1],
    by linarith [(abs_lt.mp hwη).2, hS.2]⟩
  have hss : |σ t| < R := abs_lt.mpr ⟨by linarith [hS.1, hs.1], by linarith [hS.2, hs.2]⟩
  refine ⟨triangle_of_eqs hβ C adm (HR t _ _ ((habst ht).trans_le (by linarith)) hss hsw)
    htP (hM ⟨hs.1, by linarith [hs.2]⟩) (hM ⟨hd.1, by linarith [hd.2]⟩) hw.1 hAP (heq ▸ hz.1), ?_⟩
  simp only [arc, dist_add_left]
  apply hdρ
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
  linarith [hs.2]

end HNRibbon
