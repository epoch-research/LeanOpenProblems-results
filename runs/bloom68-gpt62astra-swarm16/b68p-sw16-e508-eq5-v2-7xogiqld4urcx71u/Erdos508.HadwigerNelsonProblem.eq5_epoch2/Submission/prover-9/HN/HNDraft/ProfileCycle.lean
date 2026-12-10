import Submission.HN.HNDraft.MeshAnalytic

/-! Uniform robust contact paths from sequential compactness and a.e. positive
contact paths, and passage from a finite-scale cycle to a true blowup limit. -/
namespace HNProfile
open Set Filter MeasureTheory HNMesh HNGrid HNWidth Metric
open scoped Topology ENNReal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

def bad (μ : Measure Ω) (f : Ω → ℝ) (t : ℝ) : ℝ := μ.real {z | f z ≤ t}

/-- If a score is positive almost everywhere, its measure of bad normals
at a sufficiently small positive threshold is arbitrarily small. -/
theorem exists_small_threshold {f : Ω → ℝ} (hm : AEMeasurable f μ) (hf : ∀ᵐ x ∂μ, 0 < f x)
    {err : ℝ} (hl : 0 < err) : ∃ t > 0, bad μ f t < err := by
  let S (r : ℝ) := {x | f x ≤ r}
  have h := tendsto_measure_biInter_gt (μ := μ) (s := S) (a := 0)
    (fun _ _ ↦ nullMeasurableSet_le hm aemeasurable_const)
    (fun _ _ _ h _ hx ↦ hx.trans h) ⟨1,zero_lt_one,measure_ne_top _ _⟩
  have h0 : μ (⋂ r > 0, S r) = 0 := by
    apply measure_mono_null _ (ae_iff.mp hf)
    intro x hx hp
    have hh := mem_iInter.mp (mem_iInter.mp hx (f x / 2)) (half_pos hp)
    exact (not_le_of_gt (half_lt_self hp)) hh
  rw [h0] at h
  have ht : Tendsto (bad μ f) (𝓝[>] 0) (𝓝 0) := by
    change Tendsto (fun r ↦ (μ {x | f x ≤ r}).toReal) _ _
    simpa only [Function.comp_def, S, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal (a := 0) (by simp)).comp h
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  exact (hp.and (ht.eventually_lt_const hl)).exists

/-- A bad-set bound transfers across an error in measure. Works without any
regularity of the two functions. -/
theorem bad_le_bad_add (f g : Ω → ℝ) {a b d : ℝ} (hd : a+d ≤ b) :
    bad μ f a ≤ bad μ g b + μ.real {z | d ≤ dist (f z) (g z)} := by
  refine (measureReal_mono ?_ (μ := μ) (s₁ := {z | f z ≤ a})
    (s₂ := {z | g z ≤ b} ∪ {z | d ≤ dist (f z) (g z)})).trans (measureReal_union_le _ _)
  intro z hz
  change f z ≤ a at hz
  by_cases h : g z ≤ b
  · exact Or.inl h
  · right
    rw [Set.mem_ofPred_eq, Real.dist_eq]
    exact (by linarith : d ≤ -(f z - g z)).trans (neg_le_abs _)

/-- Positive limit score implies quantitative good edges on approximants. -/
theorem eventually_bad_small {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (hc : TendstoInMeasure μ f atTop g)
    (hg : AEMeasurable g μ) (hpos : ∀ᵐ z ∂μ, 0 < g z) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0))
    {err : ℝ} (hl : 0 < err) : ∀ᶠ n in atTop, bad μ (f n) (t n) < err := by
  obtain ⟨u,hu,hbu⟩ := exists_small_threshold hg hpos (half_pos hl)
  have H := (tendstoInMeasure_iff_measureReal_dist.mp hc (u/2) (half_pos hu)).eventually_lt_const (half_pos hl)
  filter_upwards [H, ht.eventually_lt_const (half_pos hu)] with n hn htn
  linarith [bad_le_bad_add (μ := μ) (f n) g (a := t n) (b := u) (d := u/2) (by linarith)]

/-- A positive-threshold good score descends to the limit with a small
loss in threshold and angular error. -/
theorem eventually_bad_limit {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (hc : TendstoInMeasure μ f atTop g)
    {t err : ℝ} (ht : 0<t) (hl : 0<err) :
    ∀ᶠ n in atTop, bad μ (f n) t < err → bad μ g (t/2) < 2*err := by
  have H := (tendstoInMeasure_iff_measureReal_dist.mp hc (t/2) (half_pos ht)).eventually_lt_const hl
  filter_upwards [H] with n hn h
  have HH := bad_le_bad_add (μ := μ) g (f n) (a := t/2) (b := t) (d := t/2) (by linarith)
  simp_rw [_root_.dist_comm (g _) (f n _)] at HH
  linarith

/-- The mass of five hues on a disk profile, and their pair-contact score as
functions of the normal. Independence of the scores is not assumed. -/
structure Data (P Ω : Type*) where
  m : P → Fin 5 → ℝ
  score : P → Fin 5 → Fin 5 → Ω → ℝ
  sym : ∀ p i j, score p i j = score p j i

namespace Data
variable {P : Type*} (D : Data P Ω) (μ)

/-- Contact on almost every normal, without a uniform lower score. -/
def good (p : P) : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ ∀ᵐ z ∂μ, 0 < D.score p i j z
  symm := ⟨fun i j h ↦ ⟨h.1.symm, D.sym p i j ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Quantitative contact: all but `err` of the normals exceed threshold `t`.
The uniformization and cycle arguments do not require normalized measure. -/
def robust (p : P) (t err : ℝ) : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ bad μ (D.score p i j) t < err
  symm := ⟨fun i j h ↦ ⟨h.1.symm, D.sym p i j ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

structure Limit (f : ℕ → P) (p : P) : Prop where
  mass : ∀ i, Tendsto (fun n ↦ D.m (f n) i) atTop (𝓝 (D.m p i))
  score : ∀ i j, TendstoInMeasure μ (fun n ↦ D.score (f n) i j) atTop (D.score p i j)

/-- Contact paths quantify only over positive-mass hues. -/
def PositiveConnected : Prop := ∀ p i j, 0 < D.m p i → 0 < D.m p j →
  ∃ l, Chain (D.good μ p).Adj i l j ∧ ∀ k ∈ i::l, 0 < D.m p k

/-- At true dominant endpoints, uniformly robust paths with uniformly heavy
intermediate sites, at one common positive threshold. -/
def RobustPaths (c t err : ℝ) (p : P) : Prop := ∀ i j, c ≤ D.m p i → c ≤ D.m p j →
  ∃ l, Chain (D.robust μ p t err).Adj i l j ∧ ∀ k ∈ i::l, t ≤ D.m p k

variable {μ D}

theorem Limit.good_le {p : P} {f : ℕ → P} (hlim : D.Limit μ f p)
    (hm : ∀ i j, AEMeasurable (D.score p i j) μ) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0))
    {err : ℝ} (he : 0<err) : ∀ᶠ n in atTop, D.good μ p ≤ D.robust μ (f n) (t n) err := by
  change ∀ᶠ n in atTop, ∀ ⦃i j⦄, (D.good μ p).Adj i j → (D.robust μ (f n) (t n) err).Adj i j
  apply Filter.eventually_all.mpr; intro i; apply Filter.eventually_all.mpr; intro j
  by_cases h : (D.good μ p).Adj i j
  · filter_upwards [eventually_bad_small (hlim.score i j) (hm i j) h.2 ht he] with n hn _
    exact ⟨h.1,hn⟩
  · exact Eventually.of_forall fun _ h' ↦ False.elim (h h')

theorem Limit.robust_le {p : P} {f : ℕ → P} (hlim : D.Limit μ f p) {t err : ℝ}
    (ht : 0<t) (he : 0<err) : ∀ᶠ n in atTop, D.robust μ (f n) t err ≤ D.robust μ p (t/2) (2*err) := by
  change ∀ᶠ n in atTop, ∀ ⦃i j⦄, (D.robust μ (f n) t err).Adj i j → (D.robust μ p (t/2) (2*err)).Adj i j
  apply Filter.eventually_all.mpr; intro i; apply Filter.eventually_all.mpr; intro j
  filter_upwards [eventually_bad_limit (hlim.score i j) ht he] with n hn h
  exact ⟨h.1,hn h.2⟩

theorem uniform_robust_paths (D : Data P Ω) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hex : ∀ f : ℕ → P, ∃ p φ, StrictMono φ ∧ D.Limit μ (f ∘ φ) p)
    (hmeas : ∀ p i j, AEMeasurable (D.score p i j) μ) (hcon : D.PositiveConnected μ)
    {c err : ℝ} (hc : 0<c) (he : 0<err) : ∃ t > 0, ∀ p : P, D.RobustPaths μ c t err p := by
  classical
  let d (n : ℕ) : ℝ := 1 / (n+1)
  have h0 : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  by_contra hnot
  push Not at hnot
  choose f hfail using fun n ↦ hnot (d n) (by unfold d; positivity)
  obtain ⟨q,φ,hφ,hlim⟩ := hex f
  have hsmall := h0.comp hφ.tendsto_atTop
  have hG := hlim.good_le (hmeas q) hsmall he
  have select : ∀ᶠ n in atTop, ∀ i, c ≤ D.m (f (φ n)) i → 0 < D.m q i := by
    apply Filter.eventually_all.mpr; intro i
    by_cases hq : 0 < D.m q i
    · exact Eventually.of_forall fun _ _ ↦ hq
    · have hh := (hlim.mass i).eventually_lt_const ((not_lt.mp hq).trans_lt hc)
      exact hh.mono fun _ h' bad ↦ False.elim (not_lt_of_ge bad h')
  have survive : ∀ᶠ n in atTop, ∀ i, 0 < D.m q i → d (φ n) ≤ D.m (f (φ n)) i := by
    apply Filter.eventually_all.mpr; intro i
    by_cases hq : 0 < D.m q i
    · have h1 := (hlim.mass i).eventually_const_lt (half_lt_self hq)
      have h2 := hsmall.eventually_lt_const (half_pos hq)
      exact (h1.and h2).mono fun _ ⟨hm,hd⟩ _ ↦ (hd.trans hm).le
    · exact Eventually.of_forall fun _ h' ↦ False.elim (hq h')
  obtain ⟨n,hgn,hse,hsu⟩ := (hG.and (select.and survive)).exists
  apply hfail (φ n)
  intro i j hi hj
  obtain ⟨l,hl,hv⟩ := hcon q i j (hse _ hi) (hse _ hj)
  exact ⟨l,mono_chain (fun _ _ h ↦ hgn h) hl,fun k hk ↦ hsu _ (hv k hk)⟩

/-- At a fixed scale, no two-center limit is necessary: extract a single
bounded center by compactness, and use sequential continuity of the score
in measure in the center at that fixed (positive) scale. -/
theorem single_center {rprof : ℂ → P} {t err : ℝ} (ht : 0 < t) (he : 0 < err)
    (hcont : ∀ a : ℕ → ℂ, ∀ x ∈ Q, Tendsto a atTop (𝓝 x) → D.Limit μ (rprof ∘ a) (rprof x))
    (hp : ∀ ε > 0, ∃ a ∈ Q, ∃ b ∈ Q, dist a b < ε ∧
      ¬(D.robust μ (rprof a) t err ⊔ D.robust μ (rprof b) t err).IsAcyclic) :
    ∃ x ∈ Q, ¬(D.robust μ (rprof x) (t/2) (2*err)).IsAcyclic := by
  choose a ha b hb hdist hbad using fun n : ℕ ↦ hp (1/(n+1)) (by positivity)
  obtain ⟨x,hx,φ,hφ,ha'⟩ := (show IsCompact Q from isCompact_closedBall ..).tendsto_subseq ha
  have hab : Tendsto (fun n ↦ dist (a n) (b n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hdist n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hb' : Tendsto (b ∘ φ) atTop (𝓝 x) := ha'.congr_dist (hab.comp hφ.tendsto_atTop)
  have hlimA := (hcont _ _ hx ha').robust_le ht he
  have hlimB := (hcont _ _ hx hb').robust_le ht he
  obtain ⟨n,hga,hgb⟩ := (hlimA.and hlimB).exists
  exact ⟨x,hx,fun h ↦ hbad (φ n) (h.anti (sup_le hga hgb))⟩

/-- Main cycle extraction. `W` is the underlying weak disk-profile convergence
(including any labels or tests to retain), not merely convergence of contact
scores. The result supplies a genuinely realized sequence of rescaled disks,
their bounded limiting center, their weak limit and a cyclic robust graph on
that limit. The curved annular operator is not required in this step, only the
flat scores' convergence in measure under weak profile convergence. -/
theorem exists_tangent_cycle (D : Data P Ω) (μ : Measure Ω) [IsFiniteMeasure μ]
    (W : (ℕ → P) → P → Prop) (seqW : ∀ f : ℕ → P, ∃ p φ, StrictMono φ ∧ W (f ∘ φ) p)
    (limits : ∀ f p, W f p → D.Limit μ f p) (hmF : ∀ p i j, AEMeasurable (D.score p i j) μ)
    (hcon : D.PositiveConnected μ) (S : Fin 5 → Set ℂ)
    (hmS : ∀ i, NullMeasurableSet (S i) volume) (hiS : ∀ i, UnitIndependent (S i))
    (hcS : ∀ᵐ z ∂volume, ∃ i, z ∈ S i) (prof : ℝ → ℂ → P)
    (agree : ∀ r > 0, ∀ x i, D.m (prof r x) i = mass (S i) x r)
    (fixed : ∀ r > 0, ∀ a : ℕ → ℂ, ∀ x ∈ Q, Tendsto a atTop (𝓝 x) → W (prof r ∘ a) (prof r x))
    {err : ℝ} (he : 0<err) :
    ∃ t > 0, ∃ r : ℕ → ℝ, ∃ a : ℕ → ℂ, ∃ x ∈ Q, ∃ p : P,
      (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝[>] 0) ∧ (∀ n, a n ∈ Q) ∧ Tendsto a atTop (𝓝 x) ∧
      W (fun n ↦ prof (r n) (a n)) p ∧ ¬(D.robust μ p t err).IsAcyclic := by
  have hex (f : ℕ → P) : ∃ p φ, StrictMono φ ∧ D.Limit μ (f ∘ φ) p := by
    obtain ⟨p,φ,hφ,hh⟩ := seqW f
    exact ⟨p,φ,hφ,limits _ _ hh⟩
  obtain ⟨t,ht,hp⟩ := uniform_robust_paths D μ hex hmF hcon (show 0 < (9/50:ℝ) by norm_num)
    (show 0 < err/4 by positivity)
  have ev : ∀ᶠ r in 𝓝[>] 0, 0<r ∧ ∃ x ∈ Q, ¬(D.robust μ (prof r x) (t/2) (2*(err/4))).IsAcyclic := by
    filter_upwards [eventually_close_cycle S hmS hiS hcS ht, self_mem_nhdsWithin] with r hc hr
    refine ⟨hr,single_center ht (show 0 < err/4 by positivity)
      (fun a x hx ha ↦ limits _ _ (fixed r hr a x hx ha)) ?_⟩
    apply hc
    intro z i j hi hj
    have hm := agree r hr z
    obtain ⟨l,hl,hv⟩ := hp (prof r z) i j ((hm i).symm ▸ hi) ((hm j).symm ▸ hj)
    exact ⟨l,hl,fun k hk ↦ (hm k) ▸ hv k hk⟩
  obtain ⟨r,hr,H⟩ := exists_seq_forall_of_frequently ev.frequently
  choose a ha hbad using fun n ↦ (H n).2
  obtain ⟨x,hx,φ,hφ,ha'⟩ := (show IsCompact Q from isCompact_closedBall ..).tendsto_subseq ha
  obtain ⟨p,ψ,hψ,hW⟩ := seqW (fun n ↦ prof (r (φ n)) (a (φ n)))
  have hlim := limits _ _ hW
  obtain ⟨n,hle⟩ := (hlim.robust_le (half_pos ht) (show 0 < 2*(err/4) by positivity)).exists
  refine ⟨_,half_pos (half_pos ht),r ∘ φ ∘ ψ,a ∘ φ ∘ ψ,x,hx,p,fun n ↦ (H _).1,
    (hr.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop,fun _ ↦ ha _,ha'.comp hψ.tendsto_atTop,hW,?_⟩
  have hn := fun hh ↦ hbad (φ (ψ n)) (SimpleGraph.IsAcyclic.anti hle hh)
  simpa only [(by ring : 2*(2*(err/4)) = err)] using hn

end Data
end
end HNProfile
