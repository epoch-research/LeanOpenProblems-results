import Submission.LaneBoxes16
import Submission.Scratch.FrozenIdent20

/-! The successful *limit* screen, with the original f568 tests. No change of
subsequence or choice of velocities. All four pair equations are tested against
one coefficient kernel on the unnormalized success spectator × diamond area. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Function Topology TopologicalSpace
open FW16 FW16.LaneCov Erdos101.FrozenIdent
open scoped ENNReal NNReal ProbabilityTheory
namespace Erdos101.ScreenEnd26

abbrev H (k : ℕ) (lo hi : Fin 4 → ℝ) (D : ℝ) (cap : ℝ≥0) :=
  Screen (NativePayload (Fin k) lo hi D) cap
abbrev Box (D : ℝ) := Icc (-D) D × Icc (-D) D
abbrev Vec (k : ℕ) := Fin k → ℝ

variable {k : ℕ} {lo hi : Fin 4 → ℝ} {D M : ℝ} {cap : ℝ≥0}

/-- No rescaling or conditional normalization of the stored measures. -/
abbrev N (h : H k lo hi D cap) (j : Fin 4) : FiniteMeasure (NativePayload (Fin k) lo hi D j) :=
  (h.2 j).val

def screenMeasure (cap : ℝ≥0) (j : Fin 4) : C(H k lo hi D cap, FiniteMeasure (NativePayload (Fin k) lo hi D j)) :=
  ⟨fun h => N h j, FrozenPair.Capped.unary.continuous.comp ((continuous_apply j).comp continuous_snd)⟩

/-- Unmarked marginal, into `Tag × ℝ` (closed slab, with ambient Lebesgue measure). -/
def unmark (j : Fin 4) : C(NativePayload (Fin k) lo hi D j, Tag (Fin k) lo hi j × ℝ) :=
  ⟨fun p => (p.1.1,(p.1.2:ℝ)), by fun_prop⟩

abbrev closedBand : FiniteMeasure ℝ := ⟨volume.restrict (Icc (-1:ℝ) 1), inferInstance⟩

section Scores
variable (lo hi : Fin 4 → ℝ) (k : ℕ) (D : ℝ)
local notation "Z" => NativePayload (Fin k) lo hi D

def u (j : Fin 4) : C(Z j, ℝ) := ⟨fun p => p.2.1.val, by fun_prop⟩
def v (j : Fin 4) : C(Z j, ℝ) := ⟨fun p => p.2.2.val, by fun_prop⟩

def model (θ : FlexResidual.Coeff (Vec k)) (j : Fin 4) : C(Z j, ℝ × ℝ) :=
  FlexResidual.projectiveTests
    ⟨fun p => p.1.1.1.val, by fun_prop⟩
    ⟨fun p i => (p.1.1.2 i).val, by fun_prop⟩
    ⟨fun p => p.1.2.val, by fun_prop⟩ θ

def U (θ : FlexResidual.Coeff (Vec k)) (j : Fin 4) : C(Z j, ℝ) :=
  ContinuousMap.fst.comp (model lo hi k D θ j)
def V (θ : FlexResidual.Coeff (Vec k)) (j : Fin 4) : C(Z j, ℝ) :=
  ContinuousMap.snd.comp (model lo hi k D θ j)
/-- These are equalities *on each labelled compact record*, not a replacement
of an integral by a separately specified energy. In particular the velocity is
read without a second scaling of its second coordinate. -/
theorem scoreNorm_read (j : Fin 4) (p : Z j) : scoreNorm (u lo hi k D) (v lo hi k D) j p =
    FlexResidual.energy (velo p.2) := rfl

theorem scoreDot_read (θ : FlexResidual.Coeff (Vec k)) (j : Fin 4) (p : Z j) :
    scoreDot (u lo hi k D) (v lo hi k D) (U lo hi k D) (V lo hi k D) θ j p =
      FlexResidual.dot (velo p.2) (FlexResidual.projectiveAt (p.1.1.1:ℝ)
        (fun i => (p.1.1.2 i:ℝ)) (p.1.2:ℝ) θ) := rfl
end Scores

/-- The conclusion inside `frozen_gate` on the positive flag, with all probe
coefficients *inside* the predicate and the original continuous scores. -/
def TestsAt (μ : (j:Fin 4) → FiniteMeasure (Tag (Fin k) lo hi j)) (h : H k lo hi D cap) : Prop :=
  (∀ j, (N h j).map (unmark j) = (μ j).prod closedBand) ∧
    total (screenMeasure cap) (scoreNorm (u lo hi k D) (v lo hi k D)) h = 1 ∧
    ∀ θ, total (screenMeasure cap) (scoreDot (u lo hi k D) (v lo hi k D) (U lo hi k D) (V lo hi k D) θ) h = 0

/-- Adapter when a stage bundles its continuous reads with different definitions.
Only pointwise computations on each *labelled record* are needed; no equality
of scores, of integrals or of comparison laws is an extra compatibility premise. -/
theorem testsAt_of_labelled {μ : (j:Fin 4) → FiniteMeasure (Tag (Fin k) lo hi j)} (h : H k lo hi D cap)
    (u' v' : ∀ j, C(NativePayload (Fin k) lo hi D j, ℝ))
    (U' V' : FlexResidual.Coeff (Vec k) → ∀ j, C(NativePayload (Fin k) lo hi D j, ℝ))
    (hr : ∀ j p, (u' j p, v' j p) = velo p.2)
    (hq : ∀ θ j p, (U' θ j p, V' θ j p) = FlexResidual.projectiveAt (p.1.1.1:ℝ)
      (fun i => (p.1.1.2 i:ℝ)) (p.1.2:ℝ) θ)
    (hm : ∀ j, (N h j).map (unmark j) = (μ j).prod closedBand)
    (he : total (screenMeasure cap) (scoreNorm u' v') h = 1)
    (ho : ∀ θ, total (screenMeasure cap) (scoreDot u' v' U' V' θ) h = 0) : TestsAt μ h := by
  have hu : u' = u lo hi k D := funext fun j => ContinuousMap.ext fun p => congrArg Prod.fst (hr j p)
  have hv : v' = v lo hi k D := funext fun j => ContinuousMap.ext fun p => congrArg Prod.snd (hr j p)
  have hU : U' = U lo hi k D := funext fun θ => funext fun j => ContinuousMap.ext fun p => congrArg Prod.fst (hq θ j p)
  have hV : V' = V lo hi k D := funext fun θ => funext fun j => ContinuousMap.ext fun p => congrArg Prod.snd (hq θ j p)
  exact ⟨hm, hu ▸ hv ▸ he, hu ▸ hv ▸ hU ▸ hV ▸ ho⟩

/-- A producer may first freeze the `Tag × Icc` marginal and only then
cast its offset to ℝ. This is map composition on the *same* retained measure. -/
theorem unmark_of_boxed {j : Fin 4} {n : FiniteMeasure (NativePayload (Fin k) lo hi D j)}
    {t : FiniteMeasure (Tag (Fin k) lo hi j × Icc (-1:ℝ) 1)} {μ : FiniteMeasure (Tag (Fin k) lo hi j)}
    (hbox : n.map Prod.fst = t)
    (ht : t.map (fun q => (q.1,(q.2:ℝ))) = μ.prod closedBand) : n.map (unmark j) = μ.prod closedBand := by
  apply FiniteMeasure.toMeasure_injective
  subst t
  have he := congrArg FiniteMeasure.toMeasure ht
  rw [FiniteMeasure.toMeasure_map,FiniteMeasure.toMeasure_map,Measure.map_map (by fun_prop) measurable_fst] at he
  exact he

abbrev okSet : Set (H k lo hi D cap) := {h | h.1 = true}
theorem measurableSet_okSet : MeasurableSet (okSet (k:=k) (lo:=lo) (hi:=hi) (D:=D) (cap:=cap)) :=
  measurable_fst (measurableSet_singleton true)

abbrev successBase (τ : ProbabilityMeasure (H k lo hi D cap)) : Measure (H k lo hi D cap) :=
  (τ : Measure _).restrict okSet
abbrev area (M : ℝ) : Measure E := volume.restrict (webDiamond M)
abbrev siteBase (τ : ProbabilityMeasure (H k lo hi D cap)) (M : ℝ) : Measure (H k lo hi D cap × E) :=
  (successBase τ).prod (area M)

theorem finite_restrict_base (τ : ProbabilityMeasure (H k lo hi D cap)) :
    (τ.toFiniteMeasure.restrict okSet : Measure _) = successBase τ := rfl

/-- Restricting to the successful spectator and the diamond can be done *after*
the upstream a.e. statements on the wider observer law. In particular this works
for `s` a nonzero scalar normalization of Lebesgue measure on a larger window. -/
theorem siteBase_ac (τ : ProbabilityMeasure (H k lo hi D cap)) {β : Measure (H k lo hi D cap)}
    {s : Measure E} [SFinite s] (hh : successBase τ ≪ β) (hs : area M ≪ s) :
    siteBase τ M ≪ β.prod s := hh.prod hs

theorem area_ac_smul_restrict {W : Set E} (hi : webDiamond M ⊆ W) {a : ℝ≥0∞} (ha : a ≠ 0) :
    area M ≪ a • volume.restrict W :=
  (Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set volume hi)).trans (Measure.absolutelyContinuous_smul ha)

/-- Optional four separately proved, fixed ordered-slot versions. No equality
of coefficient laws between different constructors is inferred. -/
theorem four_of_separate {X : Type*} [MeasurableSpace X] {σ : Measure X} {r : Fin 4 → Fin 4 → X → Prop}
    (h02 : ∀ᵐ w ∂σ, r 0 2 w) (h03 : ∀ᵐ w ∂σ, r 0 3 w)
    (h12 : ∀ᵐ w ∂σ, r 1 2 w) (h13 : ∀ᵐ w ∂σ, r 1 3 w) :
    ∀ i j : Fin 2, ∀ᵐ w ∂σ, r (i.castAdd 2) (j.natAdd 2) w := by
  intro i j; fin_cases i <;> fin_cases j
  exacts [h02,h03,h12,h13]

/-- Regularity of the coefficient distribution, *not* a concentration hypothesis. -/
def CoeffOK (p : Measure (Vec k)) : Prop := IsProbabilityMeasure p ∧ ∀ i, MemLp (fun c => c i) 2 p

/-- Transfer a support bound on the joint coefficient law to the kernel on the
same base. No individual fiber is required to meet the bound everywhere. -/
theorem coeffOK_of_joint_bound {X : Type*} [MeasurableSpace X] {s : Measure X} [SFinite s]
    (P : Kernel X (Vec k)) [IsMarkovKernel P] {C : ℝ}
    (hb : ∀ᵐ w ∂s.compProd P, ∀ i, |w.2 i| ≤ C) : ∀ᵐ x ∂s, CoeffOK (P x) := by
  filter_upwards [Measure.ae_ae_of_ae_compProd hb] with x hx
  refine ⟨inferInstance,fun i => MemLp.of_bound (measurable_pi_apply i).aestronglyMeasurable C ?_⟩
  exact hx.mono fun c h => (Real.norm_eq_abs _).trans_le (h i)

/-- Version with the support bound read on the original state, before
pushing to the passive site and disintegrating the ONE joint `(passive,ξ)` law. -/
theorem coeffOK_of_disintegration {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {ν : Measure Ω} {s : Measure X} [SFinite s] (P : Kernel X (Vec k)) [IsMarkovKernel P]
    {p : Ω → X} {ξ : Ω → Vec k} (hp : Measurable p) (hξ : Measurable ξ)
    (hdis : ν.map (fun ω => (p ω, ξ ω)) = s.compProd P) {C : ℝ}
    (hb : ∀ᵐ ω ∂ν, ∀ i, |ξ ω i| ≤ C) : ∀ᵐ x ∂s, CoeffOK (P x) := by
  apply coeffOK_of_joint_bound P (C:=C)
  rw [← hdis]
  apply (ae_map_iff (hp.prodMk hξ).aemeasurable ?_).2 hb
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_le ((measurable_pi_apply i).comp measurable_snd).abs measurable_const

/-- For per-lane continuous projected reads in a macro comparison, replace
just the two score functions on the *actual tagged raw law*. Both tags and both
velocity boxes are retained until the map. No disintegration of a new law. -/
theorem projected_map_congr {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (raw : Measure ((A × B) × (Box D × Box D))) (z : E) (i j : Fin 4)
    (f : Fin 4 → C(E × Box D,ℝ))
    (hf : ∀ r b, f r (z,b) = z.1 * (b.1:ℝ) + (b.2:ℝ)) :
    raw.map (Prod.map id (Prod.map (fun b => f i (z,b)) (fun b => f j (z,b)))) =
      raw.map (Prod.map id (Prod.map (fun b => z.1*(b.1:ℝ)+(b.2:ℝ)) (fun b => z.1*(b.1:ℝ)+(b.2:ℝ)))) := by
  rw [funext (hf i),funext (hf j)]

variable [Nonempty (Box D)]

abbrev readK (h : H k lo hi D cap) (j : Fin 4) : Kernel (Tag (Fin k) lo hi j × ℝ) (Box D) :=
  ((N h j).toMeasure.map (liftRead (Fin k) j)).condKernel

abbrev pairAt (L : Table (Tag (Fin k) lo hi) (ℝ × Vec k) (Fin k))
    (P : Kernel (H k lo hi D cap × E) (Vec k)) (i j : Fin 4) (w : H k lo hi D cap × E) : Prop :=
  L.PairTest (readK w.1) (fun b => (b.1:ℝ)) (fun b => (b.2:ℝ)) w.2 (P w) i j

/-- All four comparisons after taking sections on the common base. -/
abbrev Joined (τ : ProbabilityMeasure (H k lo hi D cap)) (M : ℝ)
    (L : Table (Tag (Fin k) lo hi) (ℝ × Vec k) (Fin k)) (P : Kernel (H k lo hi D cap × E) (Vec k)) :=
  ∀ᵐ h ∂successBase τ, ∀ᵐ z ∂area M, CoeffOK (P (h,z)) ∧
    ∀ i j : Fin 2, pairAt L P (i.castAdd 2) (j.natAdd 2) (h,z)

/-- Merge on one product measure, *then* take a.e. sections. This direction of
Fubini needs no joint measurability assumption on the predicates. -/
theorem merge_pairs (τ : ProbabilityMeasure (H k lo hi D cap))
    (L : Table (Tag (Fin k) lo hi) (ℝ × Vec k) (Fin k)) (P : Kernel (H k lo hi D cap × E) (Vec k))
    (hP : ∀ᵐ w ∂siteBase τ M, CoeffOK (P w))
    (hpair : ∀ i j : Fin 2, ∀ᵐ w ∂siteBase τ M, pairAt L P (i.castAdd 2) (j.natAdd 2) w) :
    Joined τ M L P :=
  Measure.ae_ae_of_ae_prod (hP.and (ae_all_iff.2 fun i => ae_all_iff.2 (hpair i)))

/-- The f875 interface already gives sections, possibly for a normalized site
law `s`. Pull conull sets back along the two dominations *separately*, without
reverse Fubini or any measurable-selection condition on pairwise AE null sets.
For `ha : a • s = area M`, `by rw [← ha]; exact Measure.smul_absolutelyContinuous`
supplies the site domination. -/
theorem join_sections (τ : ProbabilityMeasure (H k lo hi D cap))
    (L : Table (Tag (Fin k) lo hi) (ℝ × Vec k) (Fin k)) (P : Kernel (H k lo hi D cap × E) (Vec k))
    {β : Measure (H k lo hi D cap)} {s : Measure E}
    (hh : successBase τ ≪ β) (hs : area M ≪ s)
    (hq : ∀ᵐ h ∂β, ∀ᵐ z ∂s, CoeffOK (P (h,z)))
    (hp : ∀ i j : Fin 2, ∀ᵐ h ∂β, ∀ᵐ z ∂s, pairAt L P (i.castAdd 2) (j.natAdd 2) (h,z)) :
    Joined τ M L P := by
  apply hh.ae_le
  filter_upwards [hq, ae_all_iff.2 fun i => ae_all_iff.2 (hp i)] with h hq' he
  exact hs.ae_le (hq'.and (ae_all_iff.2 fun i => ae_all_iff.2 (he i)))

section Terminal
variable (hM : 0 ≤ M) (hband : ∀ j, -M ≤ lo j ∧ hi j ≤ M) (gap : ∀ i j, i < j → hi i < lo j)
  (μ : (j:Fin 4) → FiniteMeasure (Tag (Fin k) lo hi j)) [∀ j, NeZero (μ j).toMeasure]
/-- The original f860 table on the given finite positive physical spectra. -/
abbrev lanes := boxTable (Fin k) hM hband gap (fun j => (μ j).toMeasure)

variable (spanL : FlexCollapse.AESpans ((lanes hM hband gap μ).groupLaw (Fin.castAdd 2)) Prod.snd)
  (spanR : FlexCollapse.AESpans ((lanes hM hband gap μ).groupLaw (Fin.natAdd 2)) Prod.snd)
  {Λ : Measure (Fin 4 → ℝ × Vec k)} [SFinite Λ]
  (frame : E101FlexProfile.IntrinsicFrame (lanes hM hband gap μ).unary Λ Prod.fst Prod.snd)
  (haf : ∀ᵐ e ∂Λ, ∃ x y : Vec k, ∀ i, (e i).2 = x + (e i).1 • y)
  (hslot : ∀ i, Λ.map (fun e => e i) ≪ (lanes hM hband gap μ).unary)
  (hcover : (lanes hM hband gap μ).unary ≪ Measure.sum (fun i : Fin 4 => Λ.map (fun e => e i)))
  (hinj : ∀ᵐ e ∂Λ, Injective fun i => (e i).1)
  (τ : ProbabilityMeasure (H k lo hi D cap))
  (htest : ∀ᵐ h ∂τ.toMeasure, h.1 = true → TestsAt μ h)
  (P : Kernel (H k lo hi D cap × E) (Vec k))
  (hP : ∀ᵐ w ∂siteBase τ M, CoeffOK (P w))
  (hpair : ∀ i j : Fin 2, ∀ᵐ w ∂siteBase τ M, pairAt (lanes hM hband gap μ) P (i.castAdd 2) (j.natAdd 2) w)

include spanL spanR frame haf hslot hcover hinj htest in
/-- Choose one successful frozen spectator carrying ALL f568 tests, and the same
four tagged f860 comparisons at almost every diamond site. -/
theorem false_of_joined (hjoin : Joined τ M (lanes hM hband gap μ) P) (hpos : 0 < τ okSet) : False := by
  have : (ae (successBase τ)).NeBot := ae_restrict_neBot.2 (fun h0 => hpos.ne' ((τ.null_iff_toMeasure_null _).2 h0))
  have hs : ∀ᵐ h ∂successBase τ, h ∈ okSet := ae_restrict_mem measurableSet_okSet
  have ht : ∀ᵐ h ∂successBase τ, TestsAt μ h := (ae_restrict_iff' measurableSet_okSet).2 htest
  obtain ⟨h, _hok, ⟨hm, he, ho⟩, hz⟩ := (hs.and (ht.and hjoin)).exists
  exact box_no_frozen (Fin k) hM hband gap (fun j => (μ j).toMeasure) (fun j => (N h j).toMeasure)
    (fun j => congrArg FiniteMeasure.toMeasure (hm j)) spanL spanR frame haf hslot hcover hinj he ho
    (hz.mono fun z ⟨hq,h4⟩ => ⟨P (h,z), hq.1, hq.2, h4⟩)

include spanL spanR frame haf hslot hcover hinj htest hP hpair in
/-- Product-AE entry point from four (independently proved) comparison outputs. -/
theorem false_of_positive (hpos : 0 < τ okSet) : False :=
  false_of_joined hM hband gap μ spanL spanR frame haf hslot hcover hinj τ htest P
    (merge_pairs τ _ P hP hpair) hpos

include spanL spanR frame haf hslot hcover hinj htest hP hpair in
/-- Thus the success flag has zero limit mass under the comparison hypotheses. -/
theorem flag_mass_zero : τ okSet = 0 := by
  by_contra h0
  exact false_of_positive hM hband gap μ spanL spanR frame haf hslot hcover hinj τ htest P hP hpair
    (pos_iff_ne_zero.2 h0)

include μ in
/-- The flag law can use the standard weak topology of the capped measures:
positive spectra already ensure all four compact record types are nonempty. -/
theorem payload_nonempty (j : Fin 4) : Nonempty (NativePayload (Fin k) lo hi D j) := by
  obtain ⟨a, _⟩ := nonempty_of_measure_ne_zero (NeZero.ne ((μ j).toMeasure univ))
  exact ⟨((a,⟨0,by norm_num⟩),Classical.ofNonempty)⟩

include μ in
/-- No additional topological assumption in `source_flag_tendsto_zero`: both
instances for the concrete weak screen follow from the physical unary laws. -/
theorem screen_regular (cap : ℝ≥0) : BorelSpace (H k lo hi D cap) ∧ MetrizableSpace (H k lo hi D cap) := by
  have hm (j : Fin 4) : MetrizableSpace (FrozenPair.Capped (NativePayload (Fin k) lo hi D j) cap) := by
    have : Nonempty (NativePayload (Fin k) lo hi D j) := payload_nonempty μ j
    infer_instance
  have hc (j : Fin 4) : SecondCountableTopology (FrozenPair.Capped (NativePayload (Fin k) lo hi D j) cap) := by
    have := hm j
    infer_instance
  exact ⟨inferInstance,inferInstance⟩

set_option synthInstance.maxHeartbeats 120000 in
include spanL spanR frame haf hslot hcover hinj htest hP hpair in
/-- Along the *original* weakly convergent sequence of spectator laws the
unnormalized success masses tend to zero as well. The two topological classes
are those of f568 `mass_flag` (see `screen_regular`). -/
theorem source_flag_tendsto_zero [BorelSpace (H k lo hi D cap)] [MetrizableSpace (H k lo hi D cap)]
    {Ω : Type*} [MeasurableSpace Ω] (p : ProbabilityMeasure Ω)
    (vₙ : ℕ → Ω → H k lo hi D cap) (hv : ∀ n, Measurable (vₙ n))
    (hτ : Tendsto (fun n => p.map (hv n).aemeasurable) atTop (𝓝 τ)) :
    Tendsto (fun n => p {ω | (vₙ n ω).1 = true}) atTop (𝓝 0) := by
  have h := FrozenIdent.mass_flag p vₙ hv hτ ⟨Prod.fst,continuous_fst⟩
  change Tendsto (fun n => p {ω | (vₙ n ω).1 = true}) atTop (𝓝 (τ okSet)) at h
  rwa [flag_mass_zero hM hband gap μ spanL spanR frame haf hslot hcover hinj τ htest P hP hpair] at h
end Terminal
end Erdos101.ScreenEnd26
