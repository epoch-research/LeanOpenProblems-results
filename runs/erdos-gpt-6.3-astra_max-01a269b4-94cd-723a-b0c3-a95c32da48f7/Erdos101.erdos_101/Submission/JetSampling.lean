import Submission.Extensions

/-!
# Limits of normalized variations

A jet records a wire's hue and rescaled intercept together with its changes of velocity
and intercept. A bounded variation gives empirical measures on a fixed compact box. We
also record the affine-in-time displacement as an extra label, to be read at the time
coordinate of a moving observation window.
-/

/- # Compact limits of weighted wire samples

Work on the compact subtype so every continuous test is bounded. The product
convergence follows by normalizing finite measures away from zero mass.
-/

namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset
open scoped NNReal

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]

open scoped Classical in
/-- Counting measure with weight `1/n` per wire. Dropping points outside `K`
makes this defined even for exceptional indices and when `K` is empty. -/
private def wireSample (K : Set X) (L : Finset Wire) (u : Wire → X) (n : ℕ) :
    FiniteMeasure K :=
  let atom (a : Wire) : FiniteMeasure K :=
    if h : u a ∈ K then ⟨Measure.dirac (⟨u a, h⟩ : K), inferInstance⟩ else 0
  (n : ℝ≥0)⁻¹ • ∑ a ∈ L, atom a

private lemma wireSample_integral {K : Set X} {L : Finset Wire} {u : Wire → X}
    (hu : ∀ a ∈ L, u a ∈ K) (n : ℕ) (f : X → ℝ) :
    (∫ x : K, f x ∂(wireSample K L u n : Measure K)) = (∑ a ∈ L, f (u a)) / (n : ℝ) := by
  rw [wireSample, FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_sum,
    integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, NNReal.coe_inv,
    NNReal.coe_natCast, integral_finsetSum_measure, mul_comm, ← div_eq_mul_inv]
  · congr 1
    refine sum_congr rfl fun a ha => ?_
    erw [dif_pos (hu a ha), FiniteMeasure.toMeasure_mk, integral_dirac]
  · intro a ha
    erw [dif_pos (hu a ha), FiniteMeasure.toMeasure_mk]
    exact integrable_dirac enorm_lt_top

private lemma wireSample_mass {K : Set X} {L : Finset Wire} {u : Wire → X}
    (hu : ∀ a ∈ L, u a ∈ K) (n : ℕ) :
    ((wireSample K L u n).mass : ℝ) = (L.card : ℝ) / n := by
  simpa only [integral_const, FiniteMeasure.measureReal_eq_coe_coeFn, smul_eq_mul,
    sum_const, nsmul_eq_mul, mul_one, FiniteMeasure.mass] using
      wireSample_integral hu n (fun _ => 1)

private lemma wireSample_double {K : Set X} {L : Finset Wire} {u : Wire → X}
    (hu : ∀ a ∈ L, u a ∈ K) (n : ℕ) (f : X × X → ℝ) :
    (∫ x : K, ∫ y : K, f (x, y) ∂(wireSample K L u n : Measure K)
      ∂(wireSample K L u n : Measure K)) =
      (∑ a ∈ L, ∑ b ∈ L, f (u a, u b)) / (n : ℝ)^2 := by
  rw [wireSample_integral hu n (fun x => ∫ y : K, f (x, y) ∂(wireSample K L u n : Measure K)),
    pow_two, ← div_div, sum_div L (fun a => ∑ b ∈ L, f (u a, u b))]
  congr 1
  exact sum_congr rfl fun a _ => wireSample_integral hu n (fun y => f (u a, y))

variable [SecondCountableTopology X]

private lemma sample_tendsto_prod [CompactSpace X] {l : Filter ℕ}
    {p : ℕ → FiniteMeasure X} {μ : FiniteMeasure X} (h : Tendsto p l (𝓝 μ)) :
    Tendsto (fun n => (p n).prod (p n)) l (𝓝 (μ.prod μ)) := by
  by_cases hz : μ = 0
  · subst μ
    rw [FiniteMeasure.zero_prod]
    apply FiniteMeasure.tendsto_zero_of_tendsto_zero_mass
    simpa only [FiniteMeasure.mass_prod, FiniteMeasure.zero_mass, zero_mul] using h.mass.mul h.mass
  have : Nonempty X := by
    have hn : (μ : Measure X) Set.univ ≠ 0 := by
      rw [← FiniteMeasure.ennreal_mass]
      exact ENNReal.coe_ne_zero.mpr (μ.mass_nonzero_iff.mpr hz)
    obtain ⟨x, _⟩ := nonempty_of_measure_ne_zero hn
    exact ⟨x⟩
  have factor (ν : FiniteMeasure X) : ν.prod ν =
      (ν.mass * ν.mass) • (ν.normalize.prod ν.normalize).toFiniteMeasure := by
    have eq : (ν : Measure X) = ν.mass • (ν.normalize : Measure X) :=
      congrArg FiniteMeasure.toMeasure ν.self_eq_mass_smul_normalize
    apply FiniteMeasure.toMeasure_injective
    change (ν : Measure X).prod ν =
      (ν.mass * ν.mass) • (ν.normalize : Measure X).prod (ν.normalize : Measure X)
    rw [eq, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  have ht := FiniteMeasure.tendsto_normalize_of_tendsto h hz
  have hp : Tendsto (fun n => (p n).normalize.prod (p n).normalize) l
      (𝓝 (μ.normalize.prod μ.normalize)) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp (ht.prodMk_nhds ht)
  simp_rw [factor]
  exact (h.mass.mul h.mass).smul ((ProbabilityMeasure.toFiniteMeasure_continuous.tendsto _).comp hp)

private lemma sample_tendsto_double [CompactSpace X] {l : Filter ℕ}
    {p : ℕ → FiniteMeasure X} {μ : FiniteMeasure X} (h : Tendsto p l (𝓝 μ))
    (f : X × X → ℝ) (hf : Continuous f) :
    Tendsto (fun n => ∫ x, ∫ y, f (x, y) ∂(p n : Measure X) ∂(p n : Measure X)) l
      (𝓝 (∫ x, ∫ y, f (x, y) ∂(μ : Measure X) ∂(μ : Measure X))) := by
  have eq (ν : FiniteMeasure X) : (∫ z, f z ∂(ν.prod ν : Measure (X × X))) =
      ∫ x, ∫ y, f (x, y) ∂(ν : Measure X) ∂(ν : Measure X) :=
    integral_prod f (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simp_rw [← eq]
  exact ((FiniteMeasure.continuous_integral_continuousMap (⟨f, hf⟩ : C(X × X, ℝ))).tendsto _).comp
    (sample_tendsto_prod h)

/-- Extraction of weak limit backed on a common compact set K. -/
theorem compact_sample (K : Set X) (hk : IsCompact K) (L : ℕ → Finset Wire)
    (u : ℕ → Wire → X) {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    (hm : ∀ᶠ n in l, ∀ a ∈ L n, u n a ∈ K) {C : ℝ}
    (hb : ∀ᶠ n in l, ((L n).card : ℝ) ≤ C*n) :
    ∃ k ≤ l, k.NeBot ∧ ∃ ρ : Measure X, IsFiniteMeasure ρ ∧ (∀ᵐ x ∂ρ, x ∈ K) ∧
      (∀ f : X → ℝ, Continuous f → Tendsto
        (fun n : ℕ => (∑ a ∈ L n, f (u n a)) / (n : ℝ)) k (𝓝 (∫ x, f x ∂ρ))) ∧
      ∀ f : X × X → ℝ, Continuous f → Tendsto
        (fun n : ℕ => (∑ a ∈ L n, ∑ b ∈ L n, f (u n a, u n b)) / (n : ℝ)^2)
        k (𝓝 (∫ x, ∫ y, f (x, y) ∂ρ ∂ρ)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let p : ℕ → FiniteMeasure K := fun n => wireSample K (L n) (u n) n
  have hmass : ∀ᶠ n in l, (p n).mass ≤ C.toNNReal := by
    filter_upwards [hm, hb, (eventually_gt_atTop 0).filter_mono hl] with n hn hc hpos
    apply NNReal.coe_le_coe.mp
    rw [show ((p n).mass : ℝ) = _ from wireSample_mass hn n]
    exact ((div_le_iff₀ (show (0 : ℝ) < n by exact_mod_cast hpos)).mpr hc).trans
      (Real.le_coe_toNNReal C)
  have hcpt := isCompact_setOfPred_finiteMeasure_le_of_compactSpace K C.toNNReal
  obtain ⟨μ, _, hμ⟩ := hcpt.exists_mapClusterPt_of_frequently (f := p) hmass.frequently
  obtain ⟨k, hkl, hkμ⟩ := mapClusterPt_iff_ultrafilter.mp hμ
  have emb := MeasurableEmbedding.subtype_coe hk.measurableSet
  refine ⟨k, hkl, inferInstance, (μ : Measure K).map Subtype.val, inferInstance, ?_, ?_, ?_⟩
  · exact emb.ae_map_iff.mpr (.of_forall fun x => x.property)
  · intro f hf
    rw [emb.integral_map]
    let g : C(K, ℝ) := ⟨fun x => f x, hf.comp continuous_subtype_val⟩
    apply (((FiniteMeasure.continuous_integral_continuousMap g).tendsto μ).comp hkμ).congr'
    filter_upwards [hm.filter_mono hkl] with n hn
    exact wireSample_integral hn n f
  · intro f hf
    simp_rw [emb.integral_map]
    have hc : Continuous (fun z : K × K => f (z.1, z.2)) :=
      hf.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
    apply (sample_tendsto_double hkμ _ hc).congr'
    filter_upwards [hm.filter_mono hkl] with n hn
    exact wireSample_double hn n f

end
end Four

/- Sampling normalized variations of the planar line coordinates. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

/-- Locations whose entire pencil is in the open parabolic window. -/
def arena : Set P := {y | ∀ v : ℝ, |v| ≤ 1 → |y.2 - y.1*v| < width v}
def Pulse (φ : P → ℝ) := Continuous φ ∧ tsupport φ ⊆ arena

def wave (u : P) (t : ℝ) := u.2 + t*u.1
@[fun_prop] lemma cont_wave : Continuous (Function.uncurry wave) := by
  unfold Function.uncurry wave; fun_prop

/-- A jet stores (label, scaled intercept) and a first variation (A,B). -/
abbrev Jet := Deck × P
namespace Jet
abbrev s (j : Jet) := j.1.1
abbrev b (j : Jet) := j.1.2
abbrev u (j : Jet) := j.2
def pos (j : Jet) (t : ℝ) : P := (t,j.b + t*j.s.v)
def val (j : Jet) (t : ℝ) : Deck := (j.s,wave j.u t)
def box : Set Jet := (Set.univ ×ˢ Set.Icc (-3:ℝ) 3) ×ˢ Metric.closedBall (0:P) (1/8)
lemma compact_box : IsCompact box :=
  (isCompact_univ.prod isCompact_Icc).prod (isCompact_closedBall ..)
end Jet

def beam (φ : P → ℝ) (f : Deck → ℝ) (j : Jet) := ∫ t, φ (j.pos t) * f (j.val t)
def beamPair (g : ℝ) (φ : P → ℝ) (F : Deck × Deck → ℝ) (p : Jet × Jet) :=
  let y := meet g p.1.1 p.2.1
  toll g p.1.s p.2.s * (φ y * F (p.1.val y.1,p.2.val y.1))

def small (U : ℕ → Wire → P) (L : ℕ → Finset Wire) :=
  ∀ n l, ‖U n l‖ ≤ 1/8 ∧ (l ∉ L n → U n l = 0)

def jetAt (U : ℕ → Wire → P) (n : ℕ) (l : Wire) : Jet := (Scene.dataAt n l, U n l)

structure SampleJets (L : ℕ → Finset Wire) (U : ℕ → Wire → P) (k : Filter ℕ)
    (ρ : Measure Jet) : Prop where
  one : ∀ f : Jet → ℝ, Continuous f →
    Tendsto (fun n : ℕ => (∑ l ∈ L n, f (jetAt U n l)) / (n:ℝ)) k (𝓝 (∫ x, f x ∂ρ))
  two : ∀ f : Jet × Jet → ℝ, Continuous f →
    Tendsto (fun n : ℕ => (∑ l ∈ L n, ∑ m ∈ L n, f (jetAt U n l,jetAt U n m)) / (n:ℝ)^2)
      k (𝓝 (∫ x, ∫ y, f (x,y) ∂ρ ∂ρ))

/-- Empirical constraints on the limiting variation. -/
structure JetBounds (g : ℝ) (ρ : Measure Jet) : Prop where
  boxed : ∀ᵐ j ∂ρ, j ∈ Jet.box
  inside : ∀ᵐ j ∂ρ, |j.b| < width j.s.v
  actual : ∀ᵐ j ∂ρ, ∀ᵐ i ∂ρ, i.s.k ≠ j.s.k → speed g i.s j.s = j.s.v - i.s.v
  energy : 0 < ∫ j, ‖j.u‖^2 ∂ρ

/-- Two-scale constraints: line and crossing tests agree for any balance. -/
def Harmony (g : ℝ) (d : ℕ) (ν : Measure Hue) (ρ : Measure Jet) : Prop :=
  ∀ φ, Pulse φ → ∀ (f : Deck → ℝ) (F : Deck × Deck → ℝ), Continuous f → Continuous F →
    (∀ s, f (s,0) = 0) → (∀ s t : Deck, s.2 = 0 ∨ t.2 = 0 → F (s,t) = 0) →
    Scene.Balance ν d f F →
    (∫ j, beam φ f j ∂ρ) = ∫ j, ∫ i, beamPair g φ F (j,i) ∂ρ ∂ρ

/-- A continuous clipping function for tags. -/
def clip (a : ℝ) : I1 := Set.projIcc (-1:ℝ) 1 (by norm_num) a
lemma clip_id {a : ℝ} (h : |a| ≤ 1) : (clip a:ℝ) = a := by
  rw [clip, Set.projIcc_of_mem _ (show a ∈ Set.Icc (-1:ℝ) 1 from abs_le.mp h)]
@[fun_prop] theorem cont_clip : Continuous clip := continuous_projIcc (h := show (-1:ℝ) ≤ 1 by norm_num)

def record (d : ℕ) (s : Hue) (u : P) : Hue :=
  (s.k,s.2.1,fun i => if i < d then s.tag i else if i = d then clip u.1 else clip u.2)

def play (d : ℕ) (y : P) (s : Hue) : Hue :=
  (s.k,s.2.1,fun i => if i = d then clip (wave (s.tag d,s.tag (d+1)) y.1) else s.tag i)

namespace Scene
variable {g : ℝ}

theorem balance : BalanceLemma := balanceLemma (firmLemma Projects.basis_iff) fiberPush

def save (d : ℕ) (x : Scene g) (U : Wire → P) : Scene g :=
  x.dye (fun l => (record d l.hue (U l)).tag)

def openAt (d : ℕ) (y : P) (x : Scene g) : Scene g :=
  x.dye (fun l => (play d y l.hue).tag)

def scan (x : Scene g) (d : ℕ) (U : ℕ → Wire → P) (n : ℕ) (i : Z) : Scene g :=
  openAt d (atScale n i) ((act g).shift i (save d x (U n)))

def probe (φ : P → ℝ) (n : ℕ) (w : Z → ℝ) : ℝ :=
  (∑ i ∈ sq (4*n), φ (atScale n i) * w i) / (n:ℝ)^2

structure Normal (μ : Law g) (d : ℕ) (x : Scene g) : Prop where
  typical : Typical μ x
  fixed : flush d x = x
  fits : Fits d x
  debit : (act g).Macro Scene.debit (∫ y, y.debit ∂(μ : Measure (Scene g))) x

structure Regular (μ : Law g) (d : ℕ) (x : Scene g) (L : ℕ → Finset Wire) : Prop extends Normal μ d x where
  core : ∃ c : ℝ, 0 < c ∧ x.Core c L

def TestLimit (Y : ℕ → Z → Scene g) (φ : P → ℝ) (k : Filter ℕ) (ξ : Law g) :=
  ∀ f : Scene g → ℝ, Continuous f →
    Tendsto (fun n => probe φ n (fun i => f (Y n i))) k
      (𝓝 ((∫ y, φ y) * ∫ z, f z ∂(ξ : Measure (Scene g))))

def ScanLemma := ∀ {g r : ℝ} {μ : Law g} {d : ℕ} {x : Scene g} {L : ℕ → Finset Wire}
    {U : ℕ → Wire → P} {k : Filter ℕ} [k.NeBot], k ≤ atTop → 0 < g → Maximal μ r d →
  x.Regular μ d L → small U L → (∀ᶠ n in k, x.Motion n (L n) (U n)) →
  ∀ φ, Pulse φ → (∀ y, 0 ≤ φ y) → 0 < ∫ y, φ y →
  ∃ l ≤ k, l.NeBot ∧ ∃ ξ ∈ fiber μ d, TestLimit (x.scan d U) φ l ξ

def HarmonyLemma := ∀ {g r : ℝ} {μ : Law g} {d : ℕ} {x : Scene g} {L : ℕ → Finset Wire}
    {U : ℕ → Wire → P} {k : Filter ℕ} [k.NeBot] {ρ : Measure Jet} [IsFiniteMeasure ρ],
  k ≤ atTop → 0 < g → Maximal μ r d → x.Regular μ d L → small U L →
  (∀ᶠ n in k, x.Motion n (L n) (U n)) → SampleJets L U k ρ →
  Harmony g d (palette μ) ρ
end Scene
end
end Four

/- Geometry of the parabolic window and support bounds for its pulses. -/
namespace Four
noncomputable section

lemma arena_open : IsOpen arena := by
  let W := {p : P × ℝ | |p.1.2 - p.1.1 * p.2| < width p.2}
  have ho : IsOpen W := by
    unfold W width
    exact isOpen_lt (by fun_prop) (by fun_prop)
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  have hsub : ({y} : Set P) ×ˢ Set.Icc (-1 : ℝ) 1 ⊆ W := by
    rintro ⟨z, v⟩ ⟨hz, hv⟩
    change z = y at hz
    subst z
    exact hy v (abs_le.mpr hv)
  obtain ⟨U, V, hU, -, hyU, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc ho hsub
  refine ⟨U, ?_, hU, hyU rfl⟩
  intro z hz v hv
  exact @hUV (z, v) ⟨hz, hV (Set.mem_Icc.mpr (abs_le.mp hv))⟩

lemma arena_convex : Convex ℝ arena := by
  intro x hx y hy a b ha hb hab v hv
  have hI : Convex ℝ (Set.Ioo (-width v) (width v)) := convex_Ioo _ _
  have hx' : x.2 - x.1 * v ∈ Set.Ioo (-width v) (width v) := abs_lt.mp (hx v hv)
  have hy' : y.2 - y.1 * v ∈ Set.Ioo (-width v) (width v) := abs_lt.mp (hy v hv)
  change |a * x.2 + b * y.2 - (a * x.1 + b * y.1) * v| < width v
  rw [show a * x.2 + b * y.2 - (a * x.1 + b * y.1) * v =
      a * (x.2 - x.1 * v) + b * (y.2 - y.1 * v) by ring]
  exact abs_lt.mpr (hI hx' hy' ha hb hab)

lemma arena_norm {y : P} (hy : y ∈ arena) : ‖y‖ < 3 := by
  have hp := abs_lt.mp (hy 1 (by norm_num))
  have hm := abs_lt.mp (hy (-1) (by norm_num))
  norm_num [width] at hp hm
  simp only [Prod.norm_def, Real.norm_eq_abs, max_lt_iff, abs_lt]
  constructor <;> constructor <;> linarith

lemma arena_zero : (0 : P) ∈ arena := by
  intro v _
  simpa using (show 0 < width v by linarith [width_lo v])

lemma arena_meets (s : Hue) (b : ℝ) (hb : |b| < width s.v) :
    ∃ t : ℝ, (t, b + t * s.v) ∈ arena := by
  have hs : 0 < width s.v := (abs_nonneg b).trans_lt hb
  have hq : |b / width s.v| < 1 := by
    rwa [abs_div, abs_of_pos hs, div_lt_one hs]
  let t := -2 * s.v * b / width s.v
  refine ⟨t, ?_⟩
  intro w hw
  -- The offset is a strict contraction of the tangent to the width parabola.
  have ht : b + t * s.v - t * w = b / width s.v * (width w - (s.v - w) ^ 2) := by
    unfold t
    field_simp
    unfold width
    ring
  have hd : (s.v - w) ^ 2 ≤ 2 ^ 2 := by
    apply sq_le_sq' <;> linarith [abs_le.mp s.bound, abs_le.mp hw]
  have htan : |width w - (s.v - w) ^ 2| ≤ width w := by
    rw [abs_le]
    constructor <;> linarith [width_lo w, sq_nonneg (s.v - w)]
  change |b + t * s.v - t * w| < width w
  rw [ht, abs_mul]
  exact (mul_le_mul_of_nonneg_left htan (abs_nonneg _)).trans_lt
    (mul_lt_of_lt_one_left (by linarith [width_lo w]) hq)

lemma Pulse.zero {φ : P → ℝ} (h : Pulse φ) {y : P} (hy : 3 ≤ ‖y‖) : φ y = 0 := by
  by_contra hne
  exact (arena_norm (h.2 (subset_tsupport φ hne))).not_ge hy

lemma Pulse.compact {φ : P → ℝ} (h : Pulse φ) : HasCompactSupport φ := by
  refine (isCompact_closedBall (0 : P) 3).of_isClosed_subset (isClosed_tsupport φ) ?_
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (arena_norm (h.2 hy)).le

lemma Pulse.slack {φ : P → ℝ} (h : Pulse φ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : P, φ y ≠ 0 → ∀ z : P, ‖y - z‖ ≤ δ → z ∈ arena := by
  have hc : IsCompact (tsupport φ) := h.compact
  obtain ⟨δ, hδ, hsub⟩ := hc.exists_cthickening_subset_open arena_open h.2
  refine ⟨δ, hδ, ?_⟩
  intro y hy z hz
  apply hsub
  apply Metric.mem_cthickening_of_dist_le z y δ _ (subset_tsupport φ hy)
  rwa [dist_comm, dist_eq_norm]

end
end Four

/- Playback of a recorded variation changes only the additional tags. -/
namespace Four
noncomputable section

@[fun_prop] lemma cont_play (d : ℕ) : Continuous (Function.uncurry (play d)) := by
  unfold Function.uncurry play
  refine continuous_snd.fst.prodMk (continuous_snd.snd.fst.prodMk (continuous_pi fun i => ?_))
  by_cases h : i = d
  · simp only [if_pos h]
    exact cont_clip.comp (cont_wave.comp ((((cont_extra d).prodMk (cont_extra (d+1))).comp
      continuous_snd).prodMk continuous_fst.fst))
  · simp only [if_neg h]
    exact (continuous_apply i).comp continuous_snd.snd.snd

private lemma clear_play_record (d : ℕ) (y : P) (s : Hue) (u : P) :
    clear d (play d y (record d s u)) = clear d s := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  by_cases h : i < d
  · simp only [clear, play, record, Hue.tag, if_pos h, if_neg h.ne]
  · simp only [clear, if_neg h]

lemma asTag_play {u : P} {y : P} (hu : ‖u‖ ≤ 1/8) (hy : ‖y‖ ≤ 4) (d : ℕ) (s : Hue) :
    Scene.asTag d (play d y (record d s u)) = (clear d s, wave u y.1) := by
  refine Prod.ext (clear_play_record d y s u) ?_
  have hu₁ : |u.1| ≤ 1/8 := (norm_fst_le u).trans hu
  have hu₂ : |u.2| ≤ 1/8 := (norm_snd_le u).trans hu
  have hy₁ : |y.1| ≤ 4 := (norm_fst_le y).trans hy
  have hw : |wave u y.1| ≤ 1 := by
    calc
      _ ≤ |u.2| + |y.1 * u.1| := abs_add_le _ _
      _ ≤ 1/8 + 4 * (1/8) := by
        rw [abs_mul]
        exact add_le_add hu₂ (mul_le_mul hy₁ hu₁ (abs_nonneg _) (by norm_num))
      _ ≤ 1 := by norm_num
  change extra d (play d y (record d s u)) = wave u y.1
  simp [extra, play, record, Hue.tag, clip_id (hu₁.trans (by norm_num)),
    clip_id (hu₂.trans (by norm_num)), clip_id hw]

namespace Scene
variable {g : ℝ}

lemma cont_openAt (d : ℕ) : Continuous (Function.uncurry (openAt (g := g) d)) := by
  suffices h : Continuous (fun p : P × Scene g => (openAt d p.1 p.2).raw) from
    h.subtype_mk (p := fun r : Reel => r.Good g) (fun p => (openAt d p.1 p.2).good)
  have htag (i : Z) (k : Slot) :
      Continuous (fun p : P × Scene g => (play d p.1 (p.2.line i k).hue).tag) :=
    ((cont_play d).comp (continuous_fst.prodMk ((cont_line i k).fst.comp continuous_snd))).snd.snd
  exact continuous_pi fun i => ((cont_onAt i).comp continuous_snd).prodMk <|
    ((cont_raw_apply i).snd.fst.comp continuous_snd).prodMk <| continuous_pi fun k =>
      (((cont_raw_k i k).fst.fst.comp continuous_snd).prodMk (htag i k)).prodMk
        ((cont_raw_k i k).snd.comp continuous_snd)

lemma openAt_shift (d : ℕ) (y : P) (j : Z) (x : Scene g) :
    (act g).shift j (openAt d y x) = openAt d y ((act g).shift j x) :=
  Subtype.ext (dye_roll (x := x) (y := (act g).shift j x) j rfl
    (fun l => (play d y l.hue).tag)).symm

lemma fixed_clear {x : Scene g} {d : ℕ} (h : flush d x = x) {l : Wire} (hl : l ∈ x.lines) :
    clear d l.hue = l.hue := by
  obtain ⟨i, _, k, rfl⟩ := hl
  rw [← flush_hue, h]

lemma flush_scan {x : Scene g} {d : ℕ} (h : flush d x = x) (U : ℕ → Wire → P) (n : ℕ) (i : Z) :
    flush d (x.scan d U n i) = (act g).shift i x := by
  have hf : flush d (openAt d (atScale n i) (save d x (U n))) = flush d x := by
    apply Subtype.ext
    funext j
    refine Prod.ext rfl (Prod.ext rfl (funext fun k => Prod.ext (Prod.ext rfl ?_) rfl))
    exact congrArg Hue.tag (clear_play_record d (atScale n i) (x.line j k).hue (U n (x.line j k)))
  rw [scan, ← openAt_shift, flush_shift, hf, h]

lemma scan_hue (x : Scene g) (d : ℕ) (U : ℕ → Wire → P) (n : ℕ) (i : Z) (k : Slot) :
    ((x.scan d U n i).line 0 k).hue =
      play d (atScale n i) (record d (x.line i k).hue (U n (x.line i k))) := by
  rw [scan, openAt, dye_line, line_shift, zero_add, save, dye_line]
  rfl

lemma scan_live (x : Scene g) (d : ℕ) (U : ℕ → Wire → P) (n : ℕ) (i : Z) :
    (x.scan d U n i).live 0 ↔ x.live i := by
  simp only [scan, openAt, dye_live, live_shift, save, zero_add]

end Scene
end
end Four

/- Retagging preserves fineness and transports the window sums along `Wire.tint`. -/
namespace Four.Scene
noncomputable section

variable {g : ℝ}

private lemma bill_dye (x : Scene g) (f : Wire → Tags) (n : ℕ) :
    bill n (x.dye f) = bill n x := by
  classical
  have hp : (x.dye f).patch (sq n) = (x.patch (sq n)).image (fun l => l.tint (f l)) := by
    ext l
    rw [mem_patch, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, ha, k, rfl⟩
      exact ⟨x.line i k, x.mem_patch.mpr ⟨i, hi, ha, k, rfl⟩, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨i, hi, ha, k, rfl⟩ := x.mem_patch.mp hm
      exact ⟨i, hi, ha, k, rfl⟩
  unfold bill
  rw [hp, Finset.sum_image ((x.tint_inj f).mono (x.patch_sub (sq n)))]
  rfl

lemma dye_fine (x : Scene g) (f : Wire → Tags) : (x.dye f).Fine ↔ x.Fine := by
  -- In the shifted scene the tag function takes the wire back to its old coordinates.
  have shift (j : Z) : (act g).shift j (x.dye f) =
      ((act g).shift j x).dye (fun l => f (l.move (-j))) :=
    (Subtype.ext (dye_roll (x := x) (y := (act g).shift j x) j rfl f)).symm
  simp only [Fine, shift, bill_dye]

open scoped Classical in
lemma dye_win {x : Scene g} (hx : x.Fine) (f : Wire → Tags) (R : ℝ) :
    (x.dye f).win R = (x.win R).image (fun l => l.tint (f l)) := by
  ext l
  rw [((dye_fine x f).mpr hx).mem, lines_dye, Finset.mem_image]
  constructor
  · rintro ⟨⟨m, hm, rfl⟩, hb⟩
    exact ⟨m, hx.mem.mpr ⟨hm, hb⟩, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨⟨m, (hx.mem.mp hm).1, rfl⟩, (hx.mem.mp hm).2⟩

private lemma win_tint_inj {x : Scene g} (hx : x.Fine) (f : Wire → Tags) (R : ℝ) :
    Set.InjOn (fun l : Wire => l.tint (f l)) ↑(x.win R) :=
  (x.tint_inj f).mono fun _ hl => (hx.mem.mp hl).1

private lemma sum_win_dye {x : Scene g} (hx : x.Fine) (f : Wire → Tags) (R : ℝ)
    (F : Wire → ℝ) :
    (∑ l ∈ (x.dye f).win R, F l) = ∑ l ∈ x.win R, F (l.tint (f l)) := by
  classical
  rw [dye_win hx, Finset.sum_image (win_tint_inj hx f R)]

lemma dye_read (x : Scene g) (f : Hue → Tags) (h : Hue → ℝ) :
    read h (x.dye (fun l => f l.hue)) = read (fun s => h (s.k, s.2.1, f s)) x := by
  classical
  simp only [read, dye_fine]
  split
  · rename_i hx
    exact sum_win_dye hx (fun l => f l.hue) 1 (fun l => tent l.b * h l.hue)
  · rfl

lemma dye_pairs (x : Scene g) (f : Hue → Tags) (h : Duo → ℝ) :
    pairs h (x.dye (fun l => f l.hue)) =
      pairs (fun p => h ((p.1.k, p.1.2.1, f p.1), (p.2.k, p.2.2.1, f p.2))) x := by
  classical
  simp only [pairs, dye_fine]
  split
  · rename_i hx
    simp only [sum_win_dye hx]
    rfl
  · rfl

lemma Fine.save_sum {x : Scene g} (hx : x.Fine) (d : ℕ) (U : Wire → P) (R : ℝ)
    (f : Wire → ℝ) :
    (∑ l ∈ (save d x U).win R, f l) =
      ∑ l ∈ x.win R, f (l.tint (record d l.hue (U l)).tag) :=
  sum_win_dye hx (fun l => (record d l.hue (U l)).tag) R f

lemma Fine.save_card {x : Scene g} (hx : x.Fine) (d : ℕ) (U : Wire → P) (R : ℝ) :
    ((save d x U).win R).card = (x.win R).card := by
  classical
  unfold save
  rw [dye_win hx]
  exact Finset.card_image_of_injOn (win_tint_inj hx _ R)

lemma Fine.scan {x : Scene g} (hx : x.Fine) (d : ℕ) (U : ℕ → Wire → P) (n : ℕ) (i : Z) :
    (x.scan d U n i).Fine := by
  unfold Scene.scan openAt save
  rw [dye_fine]
  apply Fine.shift
  rwa [dye_fine]

end
end Four.Scene

/- Two-scale test transfer interfaces. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

def JetExtract := ∀ {g r : ℝ} {μ : Scene.Law g} {d : ℕ} {x : Scene g} {L : ℕ → Finset Wire}
    {U : ℕ → Wire → P} {k : Filter ℕ} [k.NeBot], k ≤ atTop → 0 < g → Scene.Maximal μ r d →
  x.Regular μ d L → small U L → (∀ᶠ n in k, x.Motion n (L n) (U n)) →
  (∀ᶠ n in k, ∃ l ∈ L n, ‖U n l‖ = 1/8) →
  ∃ k' ≤ k, k'.NeBot ∧ ∃ ρ : Measure Jet, IsFiniteMeasure ρ ∧ JetBounds g ρ ∧ SampleJets L U k' ρ

namespace Scene
variable {g : ℝ}

def UITransfer := ∀ {g r : ℝ} {μ : Law g} {d : ℕ} {x : Scene g} {k : Filter ℕ} [k.NeBot]
    {φ : P → ℝ} {Y : ℕ → Z → Scene g} {ξ : Law g}, k ≤ atTop → 0 < g → Maximal μ r d →
  x.Normal μ d → Pulse φ → (∀ y, 0 ≤ φ y) → (∀ n i, (Y n i).Fine) →
  (∀ n i, flush d (Y n i) = (act g).shift i x) → ξ ∈ fiber μ d → TestLimit Y φ k ξ →
  ∀ (f : Hue → ℝ) (F : Duo → ℝ), Continuous f → Continuous F →
  Tendsto (fun n => probe φ n (fun i => read f (Y n i))) k (𝓝 ((∫ y, φ y) * mass ξ f)) ∧
  Tendsto (fun n => probe φ n (fun i => pairs F (Y n i))) k (𝓝 ((∫ y, φ y) * links ξ F))

def ScanError := ∀ {g : ℝ} {μ : Law g} {d : ℕ} {x : Scene g} {L : ℕ → Finset Wire}
    {U : ℕ → Wire → P} {k : Filter ℕ} [k.NeBot], k ≤ atTop → 0 < g → x.Regular μ d L →
  small U L → (∀ᶠ n in k, x.Motion n (L n) (U n)) → ∀ φ, Pulse φ →
  Tendsto (fun n => probe φ n (fun i => fault d (x.scan d U n i))) k (𝓝 0)

def BeamLimit := ∀ {g : ℝ} {μ : Law g} {d : ℕ} {x : Scene g} {L : ℕ → Finset Wire}
    {U : ℕ → Wire → P} {k : Filter ℕ} [k.NeBot] {ρ : Measure Jet} [IsFiniteMeasure ρ],
  k ≤ atTop → x.Regular μ d L → small U L → SampleJets L U k ρ →
  ∀ φ, Pulse φ → ∀ f : Deck → ℝ, Continuous f → (∀ s, f (s,0) = 0) →
  Tendsto (fun n => probe φ n (fun i => read (fun s => f (asTag d s)) (x.scan d U n i))) k
    (𝓝 (∫ j, beam φ f j ∂ρ))

def BeamPairLimit := ∀ {g : ℝ} {μ : Law g} {d : ℕ} {x : Scene g} {L : ℕ → Finset Wire}
    {U : ℕ → Wire → P} {k : Filter ℕ} [k.NeBot] {ρ : Measure Jet} [IsFiniteMeasure ρ],
  k ≤ atTop → 0 < g → x.Regular μ d L → small U L → SampleJets L U k ρ →
  ∀ φ, Pulse φ → ∀ F : Deck × Deck → ℝ, Continuous F →
  (∀ s t : Deck, s.2 = 0 ∨ t.2 = 0 → F (s,t) = 0) →
  Tendsto (fun n => probe φ n (fun i => pairs (fun p => F (asTag d p.1,asTag d p.2))
    (x.scan d U n i))) k (𝓝 (∫ j, ∫ i, beamPair g φ F (j,i) ∂ρ ∂ρ))
end Scene
end
end Four

/- Continuity of the beam tests and integrability on the jet box. -/
namespace Four
noncomputable section
open MeasureTheory

namespace Jet

@[fun_prop] lemma continuous_pos : Continuous (Function.uncurry pos) := by
  unfold Function.uncurry pos b s Hue.v
  fun_prop

@[fun_prop] lemma continuous_val : Continuous (Function.uncurry val) :=
  continuous_fst.fst.fst.prodMk (cont_wave.comp (continuous_fst.snd.prodMk continuous_snd))

lemma integral_ok {ρ : Measure Jet} [IsFiniteMeasure ρ] (hb : ∀ᵐ j ∂ρ, j ∈ Jet.box)
    {f : Jet → ℝ} (hf : Continuous f) : Integrable f ρ := by
  rw [← Measure.restrict_eq_self_of_ae_mem hb]
  exact hf.continuousOn.integrableOn_compact compact_box

lemma integral_prod_ok {ρ : Measure Jet} [IsFiniteMeasure ρ] (hb : ∀ᵐ j ∂ρ, j ∈ Jet.box)
    {f : Jet × Jet → ℝ} (hf : Continuous f) : Integrable f (ρ.prod ρ) := by
  rw [← Measure.restrict_eq_self_of_ae_mem hb, Measure.prod_restrict]
  exact hf.continuousOn.integrableOn_compact (compact_box.prod compact_box)

end Jet

private lemma beam_integrand_cont {φ : P → ℝ} {f : Deck → ℝ} (hφ : Continuous φ)
    (hf : Continuous f) :
    Continuous (fun p : Jet × ℝ => φ (p.1.pos p.2) * f (p.1.val p.2)) :=
  (hφ.comp Jet.continuous_pos).mul (hf.comp Jet.continuous_val)

/-- The time coordinate of `j.pos t` is `t`, so the same support bound works for every jet. -/
private lemma beam_support (φ : P → ℝ) (f : Deck → ℝ) (j : Jet) :
    Function.support (fun t => φ (j.pos t) * f (j.val t)) ⊆ Prod.fst '' tsupport φ := by
  intro t ht
  exact ⟨j.pos t, subset_tsupport φ (left_ne_zero_of_mul ht), rfl⟩

lemma beam_cont {φ : P → ℝ} {f : Deck → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hf : Continuous f) : Continuous (beam φ f) := by
  rw [← continuousOn_univ]
  refine continuousOn_integral_of_compact_support
    (f := fun (j : Jet) t => φ (j.pos t) * f (j.val t)) (hc.isCompact.image continuous_fst)
    (beam_integrand_cont hφ hf).continuousOn ?_
  intro j t _ ht
  exact not_not.mp fun h => ht (beam_support φ f j h)

lemma beamPair_cont {g : ℝ} {φ : P → ℝ} {F : Deck × Deck → ℝ} (hg : 0 < g)
    (hφ : Continuous φ) (hF : Continuous F) : Continuous (beamPair g φ F) := by
  have hy : Continuous (fun p : Jet × Jet => meet g p.1.1 p.2.1) :=
    (cont_meet hg).comp (continuous_fst.fst.prodMk continuous_snd.fst)
  have ht : Continuous (fun p : Jet × Jet => toll g p.1.s p.2.s) :=
    (cont_toll hg).comp (continuous_fst.fst.fst.prodMk continuous_snd.fst.fst)
  exact ht.mul ((hφ.comp hy).mul (hF.comp
    ((Jet.continuous_val.comp (continuous_fst.prodMk hy.fst)).prodMk
      (Jet.continuous_val.comp (continuous_snd.prodMk hy.fst)))))

lemma beam_integrable (j : Jet) {φ : P → ℝ} {f : Deck → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hf : Continuous f) :
    Integrable (fun t => φ (j.pos t) * f (j.val t)) := by
  have h := (beam_integrand_cont hφ hf).comp
    (show Continuous (fun t : ℝ => (j,t)) from continuous_const.prodMk continuous_id)
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (hc.isCompact.image continuous_fst) (beam_support φ f j))

lemma beam_zero (j : Jet) (φ : P → ℝ) {f : Deck → ℝ} (hf : ∀ s, f (s,0) = 0)
    (h : j.u = 0) : beam φ f j = 0 := by
  simp [beam, Jet.val, h, wave, hf]

end
end Four

/- Extracting a finite jet measure from a moving core and passing its constraints to the limit. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

section
variable {g c : ℝ} {x : Scene g} {L : ℕ → Finset Wire} {U : ℕ → Wire → P}
    {k : Filter ℕ} [k.NeBot] {ρ : Measure Jet} [IsFiniteMeasure ρ]

/-- The first marginal is the core sample. In particular the boundary of the hull is null. -/
private lemma jets_inside {ν : Measure Hue} [IsFiniteMeasure ν]
    (hk : k ≤ atTop) (hs : SampleJets L U k ρ) (hL : Sampled (chamber ν hull) L) :
    ∀ᵐ j ∂ρ, |j.b| < width j.s.v := by
  have : IsFiniteMeasure (chamber ν hull) :=
    (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp
      (chamber_integrable aperture_hull continuous_const)
  have hproj : ρ.map Prod.fst = chamber ν hull := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
    exact tendsto_nhds_unique (hs.one (fun j => f j.1) (f.continuous.comp continuous_fst))
      ((hL f f.continuous).mono_left hk)
  have hopen := chamber_open (ν := ν) aperture_hull
  rw [← hproj] at hopen
  exact ae_of_ae_map measurable_fst.aemeasurable hopen

/-- A test for agreement of clipped and actual speed, ignoring equal slots. -/
private def gapDefect (g : ℝ) (z : Duo) : ℝ :=
  (mask z.1 z.2 * (speed g z.1 z.2 - (z.2.v - z.1.v))) ^ 2

private lemma cont_gapDefect : Continuous (gapDefect g) := by
  have hc : Continuous (Function.uncurry (speed g)) := by
    have hslots : Continuous (fun z : Duo => (z.1.k, z.2.k)) :=
      continuous_fst.fst.prodMk continuous_snd.fst
    have hlt : IsClopen {z : Duo | z.1.k < z.2.k} :=
      (isClopen_discrete {p : Slot × Slot | p.1 < p.2}).preimage hslots
    unfold Function.uncurry speed
    refine Continuous.if ?_ (by fun_prop) (by fun_prop)
    simp [hlt.frontier_eq]
  exact (cont_mask.mul (hc.sub ((cont_vel.comp continuous_snd).sub
    (cont_vel.comp continuous_fst)))).pow 2

private lemma jets_actual (hlines : ∀ n, ∀ l ∈ L n, l ∈ x.lines) (hs : SampleJets L U k ρ) :
    ∀ᵐ j ∂ρ, ∀ᵐ i ∂ρ, i.s.k ≠ j.s.k → speed g i.s j.s = j.s.v - i.s.v := by
  let F : Jet × Jet → ℝ := fun p => gapDefect g (p.2.s, p.1.s)
  have hc : Continuous F :=
    cont_gapDefect.comp (continuous_snd.fst.fst.prodMk continuous_fst.fst.fst)
  have hi : Integrable F (ρ.prod ρ) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (cont_gapDefect (g := g)).continuousOn
    exact Integrable.of_bound hc.aestronglyMeasurable C
      (.of_forall fun p => hC (p.2.s, p.1.s) (Set.mem_univ _))
  have hz : ∫ p, F p ∂ρ.prod ρ = 0 := by
    rw [integral_prod F hi]
    refine tendsto_nhds_unique_of_eventuallyEq (hs.two F hc) tendsto_const_nhds ?_
    refine .of_forall fun n => ?_
    suffices (∑ l ∈ L n, ∑ m ∈ L n, F (jetAt U n l, jetAt U n m)) = 0 by
      simp only [this, zero_div]
    refine sum_eq_zero fun l hl => sum_eq_zero fun m hm => ?_
    change (mask m.hue l.hue * (speed g m.hue l.hue - (l.v - m.v))) ^ 2 = 0
    rw [sq_eq_zero_iff]
    by_cases he : m.k = l.k
    · rw [mask, if_pos he, zero_mul]
    · rw [x.speed_eq (hlines n m hm) (hlines n l hl) he, sub_self, mul_zero]
  have hae : ∀ᵐ p ∂ρ.prod ρ, F p = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp hz
  filter_upwards [Measure.ae_ae_of_ae_prod hae] with j hj
  filter_upwards [hj] with i hi' hij
  simpa only [F, gapDefect, mask, if_neg hij, one_mul, sq_eq_zero_iff, sub_eq_zero] using hi'

omit [IsFiniteMeasure ρ] in
/-- Interpolation spreads the energy of one maximally displaced wire over the core. -/
private lemma jets_energy (hk : k ≤ atTop) (hs : SampleJets L U k ρ)
    (hg : 0 < g) (hc : 0 < c) (hcore : x.Core c L)
    (hm : ∀ᶠ n in k, x.Motion n (L n) (U n))
    (hv : ∀ᶠ n in k, ∃ l ∈ L n, ‖U n l‖ = 1/8) :
    0 < ∫ j, ‖j.u‖^2 ∂ρ := by
  obtain ⟨K, hK, hint⟩ := Scene.interpLemma g c hg hc
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have ht := hs.one (fun j => ‖j.u‖^2) (continuous_snd.norm.pow 2)
  refine lt_of_lt_of_le (show 0 < (1/8 : ℝ)^2 / K by positivity) (ge_of_tendsto ht ?_)
  filter_upwards [(eventually_gt_atTop 0).filter_mono hk, hcore.many.filter_mono hk, hm, hv]
    with n hn hcrowd hU hw
  obtain ⟨l, hl, he⟩ := hw
  have h := hint x n hn (L n) hcrowd (U n) hU l hl
  rw [he, mul_comm (n : ℝ), mul_comm K] at h
  exact (div_le_div_iff₀ hK' (Nat.cast_pos.mpr hn)).mpr h
end

/-- A normalized motion on a regular core admits a nonzero limiting jet sample. -/
theorem jetExtract : JetExtract := by
  classical
  intro g r μ d x L U k _ hk hg hmax hx hsmall hm hv
  obtain ⟨c, hc, hcore⟩ := hx.core
  have hf := hx.typical.1
  have hwin (n : ℕ) : L n ⊆ x.win (3*n) := fun _ hl => (mem_filter.mp (hcore.sub n hl)).1
  have hbox : ∀ᶠ n in k, ∀ l ∈ L n, jetAt U n l ∈ Jet.box := by
    filter_upwards [(eventually_gt_atTop 0).filter_mono hk] with n hn l hl
    refine ⟨⟨Set.mem_univ _, abs_le.mp ?_⟩, mem_closedBall_zero_iff.mpr (hsmall n l).1⟩
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    change |l.b / (n : ℝ)| ≤ 3
    rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
    exact (hf.mem.mp (hwin n hl)).2
  obtain ⟨C, _, hC⟩ := hx.typical.slow 3
  have hcard : ∀ᶠ n in k, ((L n).card : ℝ) ≤ C*n := by
    filter_upwards [hC.filter_mono hk] with n hn
    refine (Nat.cast_le.mpr (card_le_card (hwin n))).trans ?_
    simpa only [Nat.cast_ofNat] using hn
  obtain ⟨k', hkk, hne, ρ, hρ, hboxed, h1, h2⟩ :=
    compact_sample Jet.box Jet.compact_box L (jetAt U) hk hbox hcard
  have hs : SampleJets L U k' ρ := ⟨h1, h2⟩
  refine ⟨k', hkk, hne, ρ, hρ, ⟨hboxed, ?_, ?_, ?_⟩, hs⟩
  · exact jets_inside (hkk.trans hk) hs
      (coreSampleLemma hf (hx.typical.law hmax.ext.1 hmax.spend) hcore)
  · exact jets_actual (x := x) (fun n _ hl => (hf.mem.mp (hwin n hl)).1) hs
  · exact jets_energy (hkk.trans hk) hs hg hc hcore (hm.filter_mono hkk) (hv.filter_mono hkk)

end
end Four
