import Submission.Scratch.RelativeStable21

/-!
# Random-source macroscopic rerooting with a retained site

The source is the product of the *original* stationary law and normalized Lebesgue
measure on a positive-area Borel window in a fixed square. We move the base and the
source mark by the actual real displacement `r • z`; the spectator and the exact site
are recorded but not moved. The square is only a compact encoding, not the averaging
domain. No regularity of the window boundary or continuity of the base action is needed.
-/

noncomputable section
open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ENNReal NNReal symmDiff BoundedContinuousFunction

namespace E101MacroReroot1

abbrev Plane := ℝ × ℝ

/-- A bounding square and the actual measurable observation domain in it. -/
structure Window where
  radius : ℝ≥0
  domain : Set Plane
  measurable : MeasurableSet domain
  enclosed : domain ⊆ Icc (-(radius : ℝ)) radius ×ˢ Icc (-(radius : ℝ)) radius
  pos : 0 < volume domain

namespace Window

/-- Given just a bounded domain, choose a square once, independently of the source stages. -/
def ofBounded (D : Set Plane) (hm : MeasurableSet D) (hb : Bornology.IsBounded D) (hp : 0 < volume D) : Window :=
  let r := (hb.subset_closedBall 0).choose
  { radius := r.toNNReal
    domain := D
    measurable := hm
    pos := hp
    enclosed := by
      intro z hz
      have h : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp ((hb.subset_closedBall 0).choose_spec hz)
      have hr : r ≤ (r.toNNReal : ℝ) := Real.le_coe_toNNReal r
      exact ⟨abs_le.mp ((le_max_left ‖z.1‖ ‖z.2‖).trans (h.trans hr)),
        abs_le.mp ((le_max_right ‖z.1‖ ‖z.2‖).trans (h.trans hr))⟩ }

/-- In particular a nonempty bounded open diamond may be used *directly*, with no
boundary-null assumption and no second choice of subsequence after a restriction. -/
def ofOpen (D : Set Plane) (ho : IsOpen D) (hb : Bornology.IsBounded D) (hne : D.Nonempty) : Window :=
  ofBounded D ho.measurableSet hb (ho.measure_pos volume hne)

variable (W : Window)

abbrev Coord := Icc (-(W.radius : ℝ)) (W.radius : ℝ)
abbrev Site := W.Coord × W.Coord

def decode (z : W.Site) : Plane := (z.1, z.2)

def encode (z : Plane) : W.Site :=
  (projIcc (-(W.radius : ℝ)) (W.radius : ℝ) (neg_le_self W.radius.2) z.1,
   projIcc (-(W.radius : ℝ)) (W.radius : ℝ) (neg_le_self W.radius.2) z.2)

lemma dist_encode_le (v z : Plane) : dist (W.encode v) (W.encode z) ≤ dist v z := by
  have h := (LipschitzWith.projIcc (neg_le_self W.radius.2)).dist_le_mul
  rw [Prod.dist_eq, Prod.dist_eq]
  exact max_le_max (by simpa only [encode, NNReal.coe_one, one_mul] using! h v.1 z.1)
    (by simpa only [encode, NNReal.coe_one, one_mul] using! h v.2 z.2)

@[fun_prop] lemma continuous_encode : Continuous W.encode := by
  unfold encode
  fun_prop

@[fun_prop] lemma continuous_decode : Continuous W.decode := by unfold decode; fun_prop

lemma decode_encode_of_mem {z : Plane} (hz : z ∈ W.domain) : W.decode (W.encode z) = z := by
  obtain ⟨hx, hy⟩ := W.enclosed hz
  dsimp [decode, encode]
  erw [projIcc_of_mem (neg_le_self W.radius.2) hx, projIcc_of_mem (neg_le_self W.radius.2) hy]

lemma finite_volume : volume W.domain ≠ ∞ :=
  ne_top_of_le_ne_top (isCompact_Icc.prod isCompact_Icc).measure_ne_top (measure_mono W.enclosed)

/-- Normalized two-dimensional Lebesgue measure, before compact encoding. -/
def siteLaw : ProbabilityMeasure Plane :=
  ⟨ProbabilityTheory.cond volume W.domain,
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite W.pos.ne' W.finite_volume⟩

lemma ae_mem_domain : ∀ᵐ z ∂(W.siteLaw : Measure Plane), z ∈ W.domain :=
  Measure.ae_smul_measure (ae_restrict_mem W.measurable) _

lemma siteLaw_pos_of_open {U : Set Plane} (hU : IsOpen U) (hne : U.Nonempty) (hs : U ⊆ W.domain) :
    0 < (W.siteLaw : Measure Plane) U := by
  change 0 < ProbabilityTheory.cond volume W.domain U
  rw [ProbabilityTheory.cond_apply W.measurable, inter_eq_self_of_subset_right hs]
  exact ENNReal.mul_pos (ENNReal.inv_pos.mpr W.finite_volume).ne' (hU.measure_pos volume hne).ne'

/-- The site law on the compact mark space. -/
def compactSiteLaw : ProbabilityMeasure W.Site := W.siteLaw.map W.continuous_encode.measurable.aemeasurable

lemma decode_compactSiteLaw : W.compactSiteLaw.map W.continuous_decode.measurable.aemeasurable = W.siteLaw := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map W.decode (Measure.map W.encode _) = _
  rw [Measure.map_map W.continuous_decode.measurable W.continuous_encode.measurable]
  exact (Measure.map_congr (g := id) (W.ae_mem_domain.mono fun _ hz => W.decode_encode_of_mem hz)).trans Measure.map_id

/-- Preimage description of the translated domain `d + D`. -/
def shifted (d : Plane) : Set Plane := (fun z => -d + z) ⁻¹' W.domain

private lemma shifted_measurable (d : Plane) : MeasurableSet (W.shifted d) :=
  (measurable_const.add measurable_id) W.measurable

private lemma volume_shifted (d : Plane) : volume (W.shifted d) = volume W.domain :=
  (measurePreserving_add_left volume (-d)).measure_preimage W.measurable.nullMeasurableSet

/-- Haar translation continuity for the actual Borel domain; even positive-area
boundaries cause no problem. -/
theorem tendsto_shift_error :
    Tendsto (fun d => volume.real (W.shifted d ∆ W.domain)) (𝓝 0) (𝓝 0) := by
  let T : C(Plane × Plane, Plane) := ⟨fun p => -p.1 + p.2, by fun_prop⟩
  have ht := tendsto_measure_symmDiff_preimage_nhds_zero (μ := (volume : Measure Plane))
    (T.curry.continuous.tendsto 0)
    (.of_forall fun d => measurePreserving_add_left volume (-d))
    (measurePreserving_add_left volume (-(0 : Plane))) W.measurable.nullMeasurableSet W.finite_volume
  change Tendsto (fun d => volume (W.shifted d ∆ W.shifted 0)) (𝓝 0) (𝓝 0) at ht
  have he : W.shifted 0 = W.domain := by simp [shifted]
  rw [he] at ht
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht

private lemma setIntegral_sub_bound {s t : Set Plane} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hsf : volume s ≠ ∞) (htf : volume t ≠ ∞) {f : Plane → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ z, ‖f z‖ ≤ M) :
    ‖(∫ z in s, f z) - ∫ z in t, f z‖ ≤ volume.real (s ∆ t) * M := by
  classical
  have hi (u : Set Plane) (hu : MeasurableSet u) (huf : volume u ≠ ∞) :
      Integrable (u.indicator f) volume :=
    (Measure.integrableOn_of_bounded huf hf.aestronglyMeasurable (.of_forall hM)).integrable_indicator hu
  have hfin : volume (s ∆ t) ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨hsf, htf⟩) ((measure_mono symmDiff_subset_union).trans (measure_union_le _ _))
  rw [← integral_indicator hs, ← integral_indicator ht, ← integral_sub (hi s hs hsf) (hi t ht htf)]
  calc
    _ ≤ ∫ z, (s ∆ t).indicator (fun _ => M) z := by
      apply norm_integral_le_of_norm_le ((integrableOn_const hfin).integrable_indicator (hs.symmDiff ht))
      apply ae_of_all; intro z
      by_cases h₁ : z ∈ s <;> by_cases h₂ : z ∈ t <;>
        simp [h₁, h₂, Set.indicator, mem_symmDiff] <;> exact hM z
    _ = _ := by rw [integral_indicator_const _ (hs.symmDiff ht), smul_eq_mul]

/-- Uniform in the bounded measurable integrand (which may vary with the scale). -/
theorem integral_translate_bound (d : Plane) {f : Plane → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ z, ‖f z‖ ≤ M) :
    ‖(∫ z, f (d + z) ∂(W.siteLaw : Measure Plane)) - ∫ z, f z ∂(W.siteLaw : Measure Plane)‖ ≤
      (volume.real W.domain)⁻¹ * (volume.real (W.shifted d ∆ W.domain) * M) := by
  have he := (measurePreserving_add_left volume (-d)).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft (-d)).measurableEmbedding (fun z => f (d + z)) W.domain
  have he' : (∫ z in W.shifted d, f z) = ∫ z in W.domain, f (d + z) := by simpa [shifted] using he
  change ‖(∫ z, f (d + z) ∂((volume W.domain)⁻¹ • volume.restrict W.domain)) - _‖ ≤ _
  simp only [siteLaw, ProbabilityTheory.cond, ProbabilityMeasure.coe_mk, integral_smul_measure,
    ENNReal.toReal_inv, smul_eq_mul, ← mul_sub, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg), ← he']
  exact mul_le_mul_of_nonneg_left (setIntegral_sub_bound (W.shifted_measurable d) W.measurable
    (W.volume_shifted d ▸ W.finite_volume) W.finite_volume hf hM) (by positivity)

end Window

/-- Strict (not just a.e.) base action and cocycle. Only the fiber action has a continuity field. -/
structure Skew (X K : Type*) [MeasurableSpace X] [MeasurableSpace K] [TopologicalSpace K] where
  t : Plane → X → X
  a : Plane → X → K → K
  measurable_t : Measurable fun p : Plane × X => t p.1 p.2
  measurable_a : Measurable fun p : Plane × X × K => a p.1 p.2.1 p.2.2
  continuous_a : ∀ g x, Continuous (a g x)
  t_zero : ∀ x, t 0 x = x
  t_add : ∀ g v x, t (g + v) x = t g (t v x)
  a_zero : ∀ x k, a 0 x k = k
  a_add : ∀ g v x k, a (g + v) x k = a g (t v x) (a v x k)

/-- One finite-stage choice. Neither field is required to be equivariant. -/
structure Source (X H K : Type*) [MeasurableSpace X] [MeasurableSpace H] [MeasurableSpace K] where
  h : X → H
  w : X → K
  measurable_h : Measurable h
  measurable_w : Measurable w

abbrev State (W : Window) (X H K : Type*) := X × H × W.Site × K

section Construction

variable {X H K : Type*} [MeasurableSpace X] [MeasurableSpace H] [MeasurableSpace K]
  [TopologicalSpace K]
variable (W : Window) (A : Skew X K) (P : ProbabilityMeasure X) (s : Source X H K)

/-- The output function on the genuine independent product input. -/
def record (r : ℝ) (p : X × Plane) : State W X H K :=
  (A.t (r • p.2) p.1, s.h p.1, W.encode p.2, A.a (r • p.2) p.1 (s.w p.1))

@[fun_prop] theorem measurable_record (r : ℝ) : Measurable (record W A s r) := by
  have hd : Measurable (fun p : X × Plane => r • p.2) := by fun_prop
  exact (A.measurable_t.comp (hd.prodMk measurable_fst)).prodMk
    ((s.measurable_h.comp measurable_fst).prodMk ((W.continuous_encode.measurable.comp measurable_snd).prodMk
      (A.measurable_a.comp (hd.prodMk (measurable_fst.prodMk (s.measurable_w.comp measurable_fst))))))

/-- This is a pushforward, not a law supplied with an approximate-invariance hypothesis. -/
def law (r : ℝ) : ProbabilityMeasure (State W X H K) :=
  (P.prod W.siteLaw).map (measurable_record W A s r).aemeasurable

/-- Move the rooted coordinates; both the spectator and the macroscopic site are passive. -/
def move (g : Plane) (p : State W X H K) : State W X H K :=
  (A.t g p.1, p.2.1, p.2.2.1, A.a g p.1 p.2.2.2)

@[fun_prop] theorem measurable_joint_move : Measurable (fun p : Plane × State W X H K => move W A p.1 p.2) := by
  have hx : Measurable (fun p : Plane × State W X H K => p.2.1) := by fun_prop
  have he : Measurable (fun p : Plane × State W X H K => p.2.2) := by fun_prop
  exact (A.measurable_t.comp (measurable_fst.prodMk hx)).prodMk
    ((measurable_fst.comp he).prodMk ((measurable_fst.comp (measurable_snd.comp he)).prodMk
      (A.measurable_a.comp (measurable_fst.prodMk (hx.prodMk (measurable_snd.comp (measurable_snd.comp he)))))))

@[fun_prop] theorem measurable_move (g : Plane) : Measurable (move W A (H := H) g) :=
  (measurable_joint_move W A).comp (measurable_const.prodMk measurable_id)

omit [MeasurableSpace H] in
@[simp] theorem move_zero (p : State W X H K) : move W A 0 p = p := by
  simp [move, A.t_zero, A.a_zero]

omit [MeasurableSpace H] in
theorem move_add (g v : Plane) (p : State W X H K) : move W A (g + v) p = move W A g (move W A v p) := by
  simp [move, A.t_add, A.a_add]

/-- Project to the two passive coordinates together. -/
def passive (p : State W X H K) : H × W.Site := (p.2.1, p.2.2.1)

omit [TopologicalSpace K] in
@[fun_prop] theorem measurable_passive : Measurable (passive W (X := X) (H := H) (K := K)) :=
  (measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))

omit [MeasurableSpace H] in
@[simp] theorem passive_move (g : Plane) (p : State W X H K) : passive W (move W A g p) = passive W p := rfl

/-- Base and site together, with the compact site coordinates. -/
def baseSite (p : State W X H K) : X × W.Site := (p.1, p.2.2.1)

omit [TopologicalSpace K] in
@[fun_prop] theorem measurable_baseSite : Measurable (baseSite W (X := X) (H := H) (K := K)) :=
  measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))

/-- Stronger joint version: the rooted base still has law `P` independently of the sampling site. -/
theorem law_baseSite (hP : ∀ g, MeasurePreserving (A.t g) (P : Measure X) P) (r : ℝ) :
    (law W A P s r).map (measurable_baseSite W).aemeasurable = P.prod W.compactSiteLaw := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (baseSite W) (Measure.map (record W A s r) _) =
    (P : Measure X).prod (Measure.map W.encode (W.siteLaw : Measure Plane))
  have he := Measure.map_prod_map (P : Measure X) (W.siteLaw : Measure Plane) measurable_id W.continuous_encode.measurable
  rw [Measure.map_id] at he
  rw [Measure.map_map (measurable_baseSite W) (measurable_record W A s r), he]
  ext B hB
  have hm := (measurable_baseSite W).comp (measurable_record W A s r)
  have hm' : Measurable (Prod.map (id : X → X) W.encode) := measurable_id.prodMap W.continuous_encode.measurable
  rw [Measure.map_apply hm hB, Measure.map_apply hm' hB, ProbabilityMeasure.toMeasure_prod,
    Measure.prod_apply_symm (hm hB), Measure.prod_apply_symm (hm' hB)]
  apply lintegral_congr; intro z
  exact (hP (r • z)).measure_preimage ((measurable_id.prodMk (measurable_const (a := W.encode z))) hB).nullMeasurableSet

/-- Stationarity is used conditionally on each site, not asserted just after taking a limit. -/
theorem law_fst (hP : ∀ g, MeasurePreserving (A.t g) (P : Measure X) P) (r : ℝ) :
    (law W A P s r).map measurable_fst.aemeasurable = P := by
  have he := congrArg (fun ν : ProbabilityMeasure (X × W.Site) => ν.map measurable_fst.aemeasurable)
    (law_baseSite W A P s hP r)
  rw [ProbabilityMeasure.map_fst_prod] at he
  apply ProbabilityMeasure.toMeasure_injective
  exact (Measure.map_map measurable_fst (measurable_baseSite W)).symm.trans (congrArg ProbabilityMeasure.toMeasure he)

/-- Exact spectator–site independence at every finite stage. -/
theorem law_passive (r : ℝ) :
    (law W A P s r).map (measurable_passive W).aemeasurable =
      (P.map s.measurable_h.aemeasurable).prod W.compactSiteLaw := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (passive W) (Measure.map (record W A s r) _) = _
  rw [Measure.map_map (measurable_passive W) (measurable_record W A s r)]
  exact (Measure.map_prod_map _ _ s.measurable_h W.continuous_encode.measurable).symm

/-- The spectator marginal alone, written as a projection of the recorded law. -/
theorem law_spectator (r : ℝ) :
    (law W A P s r).map (measurable_fst.comp measurable_snd).aemeasurable = P.map s.measurable_h.aemeasurable := by
  have he := congrArg (fun ν : ProbabilityMeasure (H × W.Site) => ν.map measurable_fst.aemeasurable)
    (law_passive W A P s r)
  rw [ProbabilityMeasure.map_fst_prod] at he
  apply ProbabilityMeasure.toMeasure_injective
  exact (Measure.map_map measurable_fst (measurable_passive W)).symm.trans (congrArg ProbabilityMeasure.toMeasure he)

/-- Event-level conditioning on both passive coordinates preserves stationarity. No
regular conditional probabilities or exceptional sets indexed by motions occur here. -/
theorem condition_passive {μ : Measure (State W X H K)} (g : Plane)
    (hinv : MeasurePreserving (move W A g) μ μ) {B : Set (H × W.Site)} (hB : MeasurableSet B) :
    MeasurePreserving (move W A g) (ProbabilityTheory.cond μ (passive W ⁻¹' B))
      (ProbabilityTheory.cond μ (passive W ⁻¹' B)) :=
  (hinv.restrict_preimage (measurable_passive W hB)).smul_measure _

omit [TopologicalSpace K] in
/-- If the passive marginal is the product, decoding the recorded site recovers the
actual normalized planar Lebesgue law, not just an abstract compact-space variable. -/
theorem measurePreserving_readSite {μ : ProbabilityMeasure (State W X H K)} {η : ProbabilityMeasure H}
    (h : μ.map (measurable_passive W).aemeasurable = η.prod W.compactSiteLaw) :
    MeasurePreserving (fun p : State W X H K => W.decode p.2.2.1) (μ : Measure _) (W.siteLaw : Measure Plane) := by
  have h₁ : MeasurePreserving (passive W) (μ : Measure (State W X H K)) (η.prod W.compactSiteLaw : Measure (H × W.Site)) :=
    ⟨measurable_passive W, congrArg ProbabilityMeasure.toMeasure h⟩
  have h₂ : MeasurePreserving Prod.snd (η.prod W.compactSiteLaw : Measure (H × W.Site)) (W.compactSiteLaw : Measure W.Site) :=
    measurePreserving_snd
  have h₃ : MeasurePreserving W.decode (W.compactSiteLaw : Measure _) (W.siteLaw : Measure _) :=
    ⟨W.continuous_decode.measurable, congrArg ProbabilityMeasure.toMeasure W.decode_compactSiteLaw⟩
  exact h₃.comp (h₂.comp h₁)

/-- On any nonempty open subwindow (in particular a diamond) inside the source window,
restriction and normalization give a genuine stationary probability. -/
theorem condition_openSite {μ : ProbabilityMeasure (State W X H K)} {η : ProbabilityMeasure H}
    (h : μ.map (measurable_passive W).aemeasurable = η.prod W.compactSiteLaw)
    (hinv : ∀ g, MeasurePreserving (move W A (H := H) g) (μ : Measure (State W X H K)) (μ : Measure _))
    {U : Set Plane} (hU : IsOpen U) (hne : U.Nonempty) (hs : U ⊆ W.domain) :
    let ν := ProbabilityTheory.cond (μ : Measure _) ((fun p : State W X H K => W.decode p.2.2.1) ⁻¹' U)
    IsProbabilityMeasure ν ∧ ∀ g, MeasurePreserving (move W A g) ν ν := by
  constructor
  · apply ProbabilityTheory.cond_isProbabilityMeasure
    rw [(measurePreserving_readSite W h).measure_preimage hU.measurableSet.nullMeasurableSet]
    exact (W.siteLaw_pos_of_open hU hne hs).ne'
  · intro g
    exact condition_passive W A g (hinv g) ((W.continuous_decode.measurable.comp measurable_snd) hU.measurableSet)

end Construction

section Translation

variable {X H K : Type*} [MeasurableSpace X] [MeasurableSpace H] [MeasurableSpace K]
variable (W : Window) (P : ProbabilityMeasure X)

private theorem product_translate_bound (d : Plane) {F : X × Plane → ℝ} (hF : Measurable F)
    {M : ℝ} (hM : ∀ q, ‖F q‖ ≤ M) :
    ‖(∫ q, F (q.1, d + q.2) ∂(P.prod W.siteLaw : Measure (X × Plane))) -
      ∫ q, F q ∂(P.prod W.siteLaw : Measure (X × Plane))‖ ≤
      (volume.real W.domain)⁻¹ * (volume.real (W.shifted d ∆ W.domain) * M) := by
  have hm : Measurable (fun q : X × Plane => F (q.1, d + q.2)) :=
    hF.comp (measurable_fst.prodMk (measurable_const.add measurable_snd))
  rw [ProbabilityMeasure.toMeasure_prod, integral_prod_symm _
    (Integrable.of_bound hm.aestronglyMeasurable M (.of_forall fun _ => hM _)),
    integral_prod_symm _ (Integrable.of_bound hF.aestronglyMeasurable M (.of_forall hM))]
  apply W.integral_translate_bound d (hF.stronglyMeasurable.integral_prod_left'.measurable)
  intro z
  simpa using norm_integral_le_of_norm_le_const (μ := (P : Measure X)) (.of_forall fun x => hM (x,z))

variable [MetricSpace X] [MetricSpace H] [MetricSpace K]
variable (A : Skew X K) (s : Source X H K)

/-- The only discrepancy after translating the sampling variable by `g/r` is in the
recorded site. In particular no modulus of continuity of `t` or `a` in `g` occurs. -/
theorem move_record_dist (g : Plane) {r : ℝ} (hr : r ≠ 0) (x : X) (z : Plane) :
    dist (move W A g (record W A s r (x, z))) (record W A s r (x, r⁻¹ • g + z)) ≤ ‖r⁻¹ • g‖ := by
  have he : r • (r⁻¹ • g + z) = g + r • z := by rw [smul_add, smul_smul, mul_inv_cancel₀ hr, one_smul]
  simp only [move, record, he, A.t_add, A.a_add, dist_prod_same_left, dist_prod_same_right]
  exact (W.dist_encode_le _ _).trans_eq (dist_add_self_right _ _)

/-- Finite-stage error for a bounded Lipschitz test on the **whole** output space.
The terms are respectively the retained-site error and the domain-translation error. -/
theorem defect_bound (g : Plane) {r : ℝ} (hr : r ≠ 0) {f : State W X H K → ℝ}
    (hf : Measurable f) {L : ℝ≥0} (hL : LipschitzWith L f) {M : ℝ} (hM : ∀ q, ‖f q‖ ≤ M) :
    ‖(∫ q, f (move W A g q) ∂(law W A P s r : Measure _)) -
      ∫ q, f q ∂(law W A P s r : Measure _)‖ ≤
      L * ‖r⁻¹ • g‖ + (volume.real W.domain)⁻¹ * (volume.real (W.shifted (r⁻¹ • g) ∆ W.domain) * M) := by
  let d := r⁻¹ • g
  let U := (P.prod W.siteLaw : Measure (X × Plane))
  let F := f ∘ record W A s r
  let B := (f ∘ move W A g) ∘ record W A s r
  let C := fun q : X × Plane => F (q.1, d + q.2)
  have hF : Measurable F := hf.comp (measurable_record W A s r)
  have hm : Measurable (fun q => f (move W A g q)) := hf.comp (measurable_move W A g)
  have hB : Measurable B := hm.comp (measurable_record W A s r)
  have hC : Measurable C := hF.comp (measurable_fst.prodMk (measurable_const.add measurable_snd))
  change ‖(∫ q, f (move W A g q) ∂(U.map (record W A s r))) - ∫ q, f q ∂(U.map (record W A s r))‖ ≤ _
  rw [integral_map (measurable_record W A s r).aemeasurable hm.aestronglyMeasurable,
    integral_map (measurable_record W A s r).aemeasurable hf.aestronglyMeasurable]
  calc
    ‖(∫ q, B q ∂U) - ∫ q, F q ∂U‖ ≤ ‖(∫ q, B q ∂U) - ∫ q, C q ∂U‖ + ‖(∫ q, C q ∂U) - ∫ q, F q ∂U‖ :=
      norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ _ := by
      refine add_le_add ?_ (product_translate_bound W P d hF (fun _ => hM _))
      rw [← integral_sub (Integrable.of_bound hB.aestronglyMeasurable M (.of_forall fun _ => hM _))
        (Integrable.of_bound hC.aestronglyMeasurable M (.of_forall fun _ => hM _))]
      have h (q : X × Plane) : ‖B q - C q‖ ≤ L * ‖d‖ := by
        rw [← dist_eq_norm]
        exact hL.dist_le_mul_of_le (move_record_dist W A s g hr q.1 q.2)
      simpa [U] using norm_integral_le_of_norm_le_const (μ := U) (.of_forall h)

/-- Asymptotic invariance is a *conclusion* about the explicit source sequence. -/
theorem tendsto_defect (g : Plane) (S : ℕ → Source X H K) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    {f : State W X H K → ℝ} (hf : Measurable f) {L : ℝ≥0} (hL : LipschitzWith L f)
    {M : ℝ} (hM : ∀ q, ‖f q‖ ≤ M) :
    Tendsto (fun n => (∫ q, f (move W A g q) ∂(law W A P (S n) (R n) : Measure _)) -
      ∫ q, f q ∂(law W A P (S n) (R n) : Measure _)) atTop (𝓝 0) := by
  have hd : Tendsto (fun n => (R n)⁻¹ • g) atTop (𝓝 0) := by simpa using hR.inv_tendsto_atTop.smul_const g
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (g := fun n => L * ‖(R n)⁻¹ • g‖ + (volume.real W.domain)⁻¹ *
    (volume.real (W.shifted ((R n)⁻¹ • g) ∆ W.domain) * M)) (.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [hR.eventually_gt_atTop 0] with n hn
    exact defect_bound W P A (S n) g hn.ne' hf hL hM
  · simpa using (hd.norm.const_mul (L : ℝ)).add
      (((W.tendsto_shift_error.comp hd).mul_const M).const_mul (volume.real W.domain)⁻¹)

end Translation

section Limits

variable {X H K : Type*} [MeasurableSpace X] [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
  [MeasurableSpace H] [TopologicalSpace H] [MetrizableSpace H] [CompactSpace H] [BorelSpace H]
  [MeasurableSpace K] [TopologicalSpace K] [MetrizableSpace K] [CompactSpace K] [BorelSpace K]
variable (W : Window) (A : Skew X K) (P : ProbabilityMeasure X)

/-- Fixed-base stable transfer for the entire moved law. This is **not** an application
of the continuous mapping theorem to the skew action. -/
theorem tendsto_move {p : ℕ → ProbabilityMeasure (State W X H K)} {μ : ProbabilityMeasure (State W X H K)}
    (hp : Tendsto p atTop (𝓝 μ)) (hP : ∀ n, (p n).map measurable_fst.aemeasurable = P) (g : Plane) :
    Tendsto (fun n => (p n).map (measurable_move W A g).aemeasurable) atTop
      (𝓝 (μ.map (measurable_move W A g).aemeasurable)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hf := f.continuous.measurable
  simp only [ProbabilityMeasure.toMeasure_map, integral_map (measurable_move W A g).aemeasurable hf.aestronglyMeasurable]
  apply E101Relative.tendsto_integral_of_fiber_continuous hp hP (b := fun _ => ‖f‖)
  · intro k
    exact (hf.comp ((measurable_move W A g).comp (measurable_id.prodMk measurable_const))).aemeasurable
  · apply ae_of_all; intro x
    unfold move
    exact f.continuous.comp ((continuous_const (y := A.t g x)).prodMk (continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk ((A.continuous_a g x).comp (continuous_snd.comp continuous_snd)))))
  · exact integrable_const _
  · exact .of_forall fun _ _ => f.norm_coe_le_norm _

/-- Limits keep the exact joint base/site marginal as well. -/
theorem limit_baseSite (S : ℕ → Source X H K) (R : ℕ → ℝ) (hP : ∀ g, MeasurePreserving (A.t g) (P : Measure X) P)
    {μ : ProbabilityMeasure (State W X H K)} (hp : Tendsto (fun n => law W A P (S n) (R n)) atTop (𝓝 μ)) :
    μ.map (measurable_baseSite W).aemeasurable = P.prod W.compactSiteLaw := by
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp (f := baseSite W)
    (continuous_fst.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr (fun n => (law_baseSite W A P (S n) hP (R n)).symm))

omit [PolishSpace X] in
/-- Spectator–site independence is closed here: project weakly to `H` and use
continuity of product of probability measures. The spectator law need not be prescribed. -/
theorem limit_passive (S : ℕ → Source X H K) (R : ℕ → ℝ) {μ : ProbabilityMeasure (State W X H K)}
    (hp : Tendsto (fun n => law W A P (S n) (R n)) atTop (𝓝 μ)) :
    μ.map (measurable_passive W).aemeasurable =
      (μ.map (measurable_fst.comp measurable_snd).aemeasurable).prod W.compactSiteLaw := by
  have h₁ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp
    (f := passive W) (continuous_fst.comp continuous_snd |>.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  have h₂ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp (continuous_fst.comp continuous_snd)
  have ht := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    (h₂.prodMk_nhds (tendsto_const_nhds (x := W.compactSiteLaw)))
  apply tendsto_nhds_unique h₁
  apply ht.congr
  intro n
  change ((law W A P (S n) (R n)).map (measurable_fst.comp measurable_snd).aemeasurable).prod _ = _
  rw [law_spectator, law_passive]

/-- Every weak limit of the source sequence is stationary on the full recorded state. -/
theorem limit_invariant (S : ℕ → Source X H K) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hP : ∀ g, MeasurePreserving (A.t g) (P : Measure X) P) {μ : ProbabilityMeasure (State W X H K)}
    (hp : Tendsto (fun n => law W A P (S n) (R n)) atTop (𝓝 μ)) (g : Plane) :
    MeasurePreserving (move W A (H := H) g) (μ : Measure (State W X H K)) (μ : Measure _) := by
  let : MetricSpace X := metrizableSpaceMetric X
  let : MetricSpace H := metrizableSpaceMetric H
  let : MetricSpace K := metrizableSpaceMetric K
  let p n := law W A P (S n) (R n)
  have hmove := tendsto_move W A P hp (fun n => law_fst W A P (S n) hP (R n)) g
  have hlim : Tendsto (fun n => (p n).map (measurable_move W A g).aemeasurable) atTop (𝓝 μ) := by
    apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
    rintro f hf ⟨L,hL⟩
    let F : State W X H K →ᵇ ℝ := ⟨⟨f, hL.continuous⟩, hf⟩
    have hb : ∀ q, ‖f q‖ ≤ ‖F‖ := F.norm_coe_le_norm
    have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hp F
    have hd := tendsto_defect W P A g S hR hL.continuous.measurable hL hb
    simp only [ProbabilityMeasure.toMeasure_map, integral_map (measurable_move W A g).aemeasurable
      hL.continuous.measurable.aestronglyMeasurable]
    simpa only [F, BoundedContinuousFunction.coe_mk, ContinuousMap.coe_mk, sub_add_cancel, zero_add] using hd.add ht
  exact ⟨measurable_move W A g, congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hmove hlim)⟩

/-- Compactness uses tightness of the fixed base law and compactness of the *whole*
fiber `H × Site × K`. -/
theorem exists_subsequence (S : ℕ → Source X H K) (R : ℕ → ℝ)
    (hP : ∀ g, MeasurePreserving (A.t g) (P : Measure X) P) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure (State W X H K)), StrictMono φ ∧
      Tendsto (fun n => law W A P (S (φ n)) (R (φ n))) atTop (𝓝 μ) := by
  let p n := law W A P (S n) (R n)
  have hc : IsCompact (closure (range p)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply IsTightMeasureSet.prodMk _ IsTightMeasureSet.of_compactSpace
    apply (isTightMeasureSet_singleton (μ := (P : Measure X))).subset
    rintro _ ⟨_, ⟨_, ⟨n,rfl⟩,rfl⟩,rfl⟩
    exact congrArg ProbabilityMeasure.toMeasure (law_fst W A P (S n) hP (R n))
  obtain ⟨μ, _, φ, hφ, hμ⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨φ, μ, hφ, hμ⟩

/-- Random-source macroscopic rerooting. **One subsequence** suffices for **every
fixed real motion**. The marginal on `(H, Site)` is a product; no independence from
the transported mark, or from the rooted base conditional on `H`, is asserted. -/
theorem exists_invariant_limit (S : ℕ → Source X H K) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hP : ∀ g, MeasurePreserving (A.t g) (P : Measure X) P) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure (State W X H K)), StrictMono φ ∧
      Tendsto (fun n => law W A P (S (φ n)) (R (φ n))) atTop (𝓝 μ) ∧
      μ.map measurable_fst.aemeasurable = P ∧
      (∀ g, MeasurePreserving (move W A (H := H) g) (μ : Measure (State W X H K)) (μ : Measure _)) ∧
      μ.map (measurable_passive W).aemeasurable =
        (μ.map (measurable_fst.comp measurable_snd).aemeasurable).prod W.compactSiteLaw := by
  obtain ⟨φ, μ, hφ, hp⟩ := exists_subsequence W A P S R hP
  exact ⟨φ, μ, hφ, hp, E101Relative.map_fst_limit hp (fun n => law_fst W A P _ hP _),
    limit_invariant W A P (S ∘ φ) (hR.comp hφ.tendsto_atTop) hP hp, limit_passive W A P (S ∘ φ) (R ∘ φ) hp⟩

end Limits

end E101MacroReroot1
