import Submission.OrdinaryDefect1

/-!
# A positive row signal from moving ordinary windows

All radii are physical stage radii, as in `OrdinaryMacro1`. Only the count constant,
finite witness, and times at which a sample/label becomes good may depend on the sample.
The finite producer is defined on the **utility gate subtype only**. Its two fields are
extended by an unsuccessful screen and the zero mark, not by a choice of global tangent.
The final `φ` indexes the caller's original `R`, `keep`, and geometry. There is no
subsequence or weak law to supply to the finite producer.
-/

noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal BoundedContinuousFunction
open Erdos101.Ordinary29 (Layout OrdinaryModel)
open E101MacroReroot1 (Plane Source Window State)
open E101RosterSelect1 (Mark read energy zeroMark)
open E101OrdinaryMacro1 (SourceRows IsRowLimit)
namespace E101WindowSignal1

variable {Ω : Type*} [MeasurableSpace Ω] {L : Layout Ω} {R : ℕ → ℝ}

/-- `geometry n` is the finite geometric utility test, e.g. the two-window condition.
Do not put the nonmeasurable failure/witness test here. -/
structure Windows (L : Layout Ω) (R : ℕ → ℝ) where
  keep : ℕ → Ω → Finset ℕ
  measurable_keep : ∀ n, Measurable (keep n)
  sub_slab : ∀ n x, keep n x ⊆ L.slab x (R n)
  geometry : ℕ → Set Ω
  measurable_geometry : ∀ n, MeasurableSet (geometry n)

namespace Windows
variable (V : Windows L R)

def bad (n : ℕ) (x : Ω) : Finset ℕ := L.slab x (R n) \ V.keep n x

theorem measurable_bad (n : ℕ) : Measurable (V.bad n) :=
  (measurable_of_countable (fun p : Finset ℕ × Finset ℕ => p.1 \ p.2)).comp
    ((L.measurable_slab _).prodMk (V.measurable_keep n))

theorem keep_eq (n : ℕ) (x : Ω) : V.keep n x = L.slab x (R n) \ V.bad n x := by
  ext i; simp only [bad, Finset.mem_sdiff]; exact ⟨fun h => ⟨V.sub_slab n x h,fun k => k.2 h⟩,
    fun ⟨h,k⟩ => by_contra fun hn => k ⟨h,hn⟩⟩

/-- Two numerical tests on the TRUE full slab and its actual loss, not on zero-filled
statistics. On this Borel domain the callback has both budgets and the geometric test. -/
def gate (C n : ℕ) (d : ℝ) : Set Ω := {x | x ∈ V.geometry n ∧
  ((L.slab x (R n)).card : ℝ) ≤ C * R n ∧ ((V.bad n x).card : ℝ) ≤ d * R n}

theorem measurable_gate (C n : ℕ) (d : ℝ) : MeasurableSet (V.gate C n d) := by
  have card := measurable_of_countable (fun s : Finset ℕ => (s.card : ℝ))
  exact (V.measurable_geometry n).inter ((measurableSet_le (card.comp (L.measurable_slab _))
    measurable_const).inter (measurableSet_le (card.comp (V.measurable_bad n)) measurable_const))

/-- Exception argument actually supplied to the row theorem. It is not necessary or
correct to assert uniform smallness of the *unmodified* bad roster on all samples. -/
def charged (C n : ℕ) (d : ℝ) (x : Ω) : Finset ℕ := by
  classical exact if x ∈ V.gate C n d then V.bad n x else ∅

theorem measurable_charged (C n : ℕ) (d : ℝ) : Measurable (V.charged C n d) := by
  classical exact Measurable.ite (V.measurable_gate C n d) (V.measurable_bad n) measurable_const

theorem charged_le (C n : ℕ) {d : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ R n) (x : Ω) :
    ((V.charged C n d x).card : ℝ) ≤ d * R n := by
  classical by_cases h : x ∈ V.gate C n d
  · simpa only [charged,if_pos h] using h.2.2
  · simpa only [charged,if_neg h,Finset.card_empty,Nat.cast_zero] using mul_nonneg hd hr

/-- Convenience for f11: discard names may even contain dummies or lines outside the
current slab. No such names are charged to the local row exception set. -/
def ofDiscard (L : Layout Ω) (R : ℕ → ℝ) (lost : ℕ → Ω → Finset ℕ)
    (hm : ∀ n, Measurable (lost n)) (geom : ℕ → Set Ω) (hg : ∀ n, MeasurableSet (geom n)) : Windows L R where
  keep n x := L.slab x (R n) \ lost n x
  measurable_keep n := (measurable_of_countable (fun p : Finset ℕ × Finset ℕ => p.1 \ p.2)).comp
    ((L.measurable_slab _).prodMk (hm n))
  sub_slab _ _ := Finset.sdiff_subset
  geometry := geom
  measurable_geometry := hg

theorem bad_ofDiscard (lost : ℕ → Ω → Finset ℕ) (hm : ∀ n, Measurable (lost n))
    (geom : ℕ → Set Ω) (hg : ∀ n, MeasurableSet (geom n)) (n : ℕ) (x : Ω) :
    (ofDiscard L R lost hm geom hg).bad n x = L.slab x (R n) ∩ lost n x := by
  ext i; simp only [bad,ofDiscard,Finset.mem_sdiff,Finset.mem_inter]; tauto

/-- Export the clipping budget on ORIGINAL stage numbers. Between two selected indices
we use the preceding dyadic precision. Eventual passage is only claimed on the thinning. -/
private theorem budget {P : Measure Ω} [IsFiniteMeasure P] (hr : ∀ n, 0 < R n)
    (hs : ∀ᵐ x ∂P, Tendsto (fun n => ((V.bad n x).card : ℝ) / R n) atTop (𝓝 0)) :
    ∃ (δ : ℕ → ℝ) (α : ℕ → ℕ), (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧ StrictMono α ∧
      ∀ᵐ x ∂P, ∀ᶠ j in atTop, ((V.bad (α j) x).card : ℝ) ≤ δ (α j) * R (α j) := by
  obtain ⟨α,G,B,hα,_,hG,_,he,hb⟩ := E101DefectGate1.cut_bad_rosters V.bad V.measurable_bad R hr hs
  let p n := Nat.findGreatest (fun j => α j ≤ n) n
  have hp j : p (α j) = j := Nat.findGreatest_eq_iff.mpr
    ⟨hα.id_le j, fun _ => le_rfl, fun _ h _ => (hα h).not_ge⟩
  have hlarge : Tendsto p atTop atTop := tendsto_atTop.mpr fun k =>
    (eventually_ge_atTop (α k)).mono fun _ h => Nat.le_findGreatest ((hα.id_le k).trans h) h
  let δ n := (1/2 : ℝ)^(p n)
  refine ⟨δ,α,fun _ => pow_pos (by norm_num) _,
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp hlarge,hα,?_⟩
  exact hG.mono fun x hx => hx.mono fun j hj => by simpa only [he j x hj,δ,hp] using hb j x

end Windows

variable {A : ℝ} {D : ℕ → ℝ} {H : ℕ → Type*} [∀ C, MeasurableSpace (H C)] [∀ C, TopologicalSpace (H C)]
  {V : Windows L R} {cert : ℕ → Ω → Finset ℕ → Prop}

/-- Precalibrated finite callback. `cert n x T` is a finite-witness certificate; it is
NOT a measurable input to `onGate`. It can for example be nonmembership on `T` in the
restricted model. `normalized` is a *specification of the chosen finite source on its
clopen success*, not existence of fits on restrictions of a chosen infinite array. -/
structure FiniteSource (V : Windows L R) (A : ℝ) (D : ℕ → ℝ) (H : ℕ → Type*)
    [∀ C, MeasurableSpace (H C)] [∀ C, TopologicalSpace (H C)] (cert : ℕ → Ω → Finset ℕ → Prop) where
  nonneg : ∀ C, 0 ≤ D C
  success : ∀ C, Set (H C)
  clopen : ∀ C, IsClopen (success C)
  blank : ∀ C, H C
  blank_fails : ∀ C, blank C ∉ success C
  onGate : ∀ C n d, Source (V.gate C n d) (H C) (Mark ℕ (D C))
  rows : ∀ C n d (x : V.gate C n d), SourceRows L x.1 (R n) A (V.bad n x.1) ((onGate C n d).w x)
  supported : ∀ C n d (x : V.gate C n d), (onGate C n d).h x ∈ success C →
    ∀ i ∉ V.keep n x.1, read ((onGate C n d).w x) i = (0,0)
  normalized : ∀ C n d (x : V.gate C n d), (onGate C n d).h x ∈ success C →
    energy (V.keep n) x.1 ((onGate C n d).w x) = R n
  detect : ∀ C n d (x : V.gate C n d) T, cert n x.1 T → T ⊆ V.keep n x.1 → (onGate C n d).h x ∈ success C

namespace FiniteSource
variable (p : FiniteSource V A D H cert)

/-- Total Borel stage before rerooting. All indices below refer to original stages. -/
def source (C : ℕ) (δ : ℕ → ℝ) (n : ℕ) : Source Ω (H C) (Mark ℕ (D C)) := by
  classical
  let G := V.gate C n (δ n)
  let s := p.onGate C n (δ n)
  exact ⟨fun x => if h : x ∈ G then s.h ⟨x,h⟩ else p.blank C,
    fun x => if h : x ∈ G then s.w ⟨x,h⟩ else zeroMark ℕ (p.nonneg C),
    s.measurable_h.dite measurable_const (V.measurable_gate ..),
    s.measurable_w.dite measurable_const (V.measurable_gate ..)⟩

variable {C n : ℕ} {δ : ℕ → ℝ} {x : Ω}

theorem on_gate (h : x ∈ V.gate C n (δ n)) :
    (p.source C δ n).h x = (p.onGate C n (δ n)).h ⟨x,h⟩ ∧
    (p.source C δ n).w x = (p.onGate C n (δ n)).w ⟨x,h⟩ ∧ V.charged C n (δ n) x = V.bad n x := by
  simp only [source,Windows.charged,dif_pos h,if_pos h,and_self]

theorem off_gate (h : x ∉ V.gate C n (δ n)) :
    (p.source C δ n).h x = p.blank C ∧ (p.source C δ n).w x = zeroMark ℕ (p.nonneg C) ∧
    V.charged C n (δ n) x = ∅ := by simp only [source,Windows.charged,dif_neg h,if_neg h,and_self]

theorem source_rows (C n : ℕ) (δ : ℕ → ℝ) (x : Ω) :
    SourceRows L x (R n) A (V.charged C n (δ n) x) ((p.source C δ n).w x) := by
  by_cases h : x ∈ V.gate C n (δ n)
  · rw [(p.on_gate h).2.1,(p.on_gate h).2.2]; exact p.rows C n _ ⟨x,h⟩
  · rw [(p.off_gate h).2.1]; exact E101OrdinaryMacro1.sourceRows_zero L x _ _ _ (p.nonneg C)

/-- On success the two estimates concern the literal f558 slab and its true difference.
The support and energy refer to precisely the same selected array. -/
theorem success_spec (h : (p.source C δ n).h x ∈ p.success C) :
    x ∈ V.gate C n (δ n) ∧ (∀ i ∉ V.keep n x, read ((p.source C δ n).w x) i = (0,0)) ∧
    energy (V.keep n) x ((p.source C δ n).w x) = R n := by
  have hg : x ∈ V.gate C n (δ n) := by
    by_contra hf; exact p.blank_fails C ((p.off_gate hf).1 ▸ h)
  obtain ⟨hh,hw,_⟩ := p.on_gate hg
  rw [hh] at h; rw [hw]
  exact ⟨hg,p.supported C n _ ⟨x,hg⟩ h,p.normalized C n _ ⟨x,hg⟩ h⟩

/-- Push the *restricted base law* through the actual spectator, for f568/f673. -/
def flaggedLaw (P : ProbabilityMeasure Ω) (C : ℕ) (δ : ℕ → ℝ) (n : ℕ) : FiniteMeasure (H C) :=
  (P.toFiniteMeasure.restrict ((p.source C δ n).h ⁻¹' p.success C)).map (p.source C δ n).h

section Moments
variable [∀ C, CompactSpace (H C)] [∀ C, BorelSpace (H C)]
  {P : ProbabilityMeasure Ω} {φ : ℕ → ℕ} {τ : ProbabilityMeasure (H C)}
  (hweak : Tendsto (fun j => P.map (p.source C δ (φ j)).measurable_h.aemeasurable) atTop (𝓝 τ))

include hweak

/-- Continuous empirical tests on the SAME successes. No continuity in the original
sample, probability conditioning, or further choice of subsequence. -/
theorem success_moment (f : C(H C, ℝ)) :
    Tendsto (fun j => ∫ x in (p.source C δ (φ j)).h ⁻¹' p.success C,
      f ((p.source C δ (φ j)).h x) ∂(P : Measure Ω)) atTop (𝓝 (∫ y in p.success C, f y ∂(τ : Measure (H C)))) := by
  let g : H C →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨(p.success C).indicator f,(p.clopen C).continuous_indicator f.continuous⟩
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak g
  change Tendsto (fun j => ∫ y, (p.success C).indicator f y ∂(P.map (p.source C δ (φ j)).measurable_h.aemeasurable : Measure (H C))) atTop
    (𝓝 (∫ y, (p.success C).indicator f y ∂(τ : Measure (H C)))) at ht
  simp only [integral_indicator (p.clopen C).2.measurableSet] at ht
  apply ht.congr; intro j
  exact setIntegral_map (p.clopen C).2.measurableSet f.continuous.measurable.aestronglyMeasurable
    (p.source C δ (φ j)).measurable_h.aemeasurable


theorem flaggedLaw_tendsto : Tendsto (fun j => p.flaggedLaw P C δ (φ j)) atTop
    (𝓝 (τ.toFiniteMeasure.restrict (p.success C))) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr; intro f
  apply (p.success_moment hweak f.toContinuousMap).congr; intro j
  exact (integral_map (p.source C δ (φ j)).measurable_h.aemeasurable
    f.continuous.measurable.aestronglyMeasurable).symm

/-- Both the unnormalized positive restriction and its probability normalization can be
used. The latter is nondegenerate on every sufficiently late source in this same sequence. -/
theorem normalize_success [Nonempty (H C)] (hp : 0 < (τ : Measure (H C)).real (p.success C)) :
    0 < (τ.toFiniteMeasure.restrict (p.success C)).mass ∧
    (∀ᶠ j in atTop, 0 < (p.flaggedLaw P C δ (φ j)).mass) ∧
    Tendsto (fun j => (p.flaggedLaw P C δ (φ j)).normalize) atTop
      (𝓝 (τ.toFiniteMeasure.restrict (p.success C)).normalize) := by
  have h : 0 < τ.toFiniteMeasure (p.success C) := NNReal.coe_pos.mp hp
  have hm : 0 < (τ.toFiniteMeasure.restrict (p.success C)).mass := by rwa [FiniteMeasure.restrict_mass]
  have ht := p.flaggedLaw_tendsto hweak
  exact ⟨hm,ht.mass.eventually_const_lt hm,FiniteMeasure.tendsto_normalize_of_tendsto ht
    ((FiniteMeasure.restrict_nonzero_iff ..).mpr h.ne')⟩

/-- The limiting mass of the successes is genuinely the limiting normalized residual
energy on those samples, not just the probability of some unrelated Boolean mark. -/
theorem energy_limit (hr : ∀ n, 0 < R n) :
    Tendsto (fun j => ∫ x in (p.source C δ (φ j)).h ⁻¹' p.success C,
      energy (V.keep (φ j)) x ((p.source C δ (φ j)).w x) / R (φ j) ∂(P : Measure Ω)) atTop
      (𝓝 ((τ : Measure (H C)).real (p.success C))) := by
  have ht := p.success_moment hweak (1 : C(H C, ℝ))
  simp only [ContinuousMap.one_apply,setIntegral_const,smul_eq_mul,mul_one] at ht
  apply ht.congr; intro j
  rw [← mul_one ((P : Measure Ω).real _), ← smul_eq_mul, ← setIntegral_const]
  apply setIntegral_congr_fun ((p.source C δ (φ j)).measurable_h (p.clopen C).2.measurableSet)
  intro x hx; dsimp only; rw [(p.success_spec hx).2.2,div_self (hr _).ne']
end Moments

end FiniteSource

section Ordinary
variable [AddAction Plane Ω] [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω] {P : ProbabilityMeasure Ω}
  (O : OrdinaryModel (AddMonoidHom.id Plane) (P : Measure Ω)) (W : Window)
  [∀ C, MetrizableSpace (H C)] [∀ C, CompactSpace (H C)] [∀ C, BorelSpace (H C)]
  {V : Windows O.layout R} (p : FiniteSource V A D H cert)

/-- One count bound, one vanishing deterministic budget on the ORIGINAL index, one
original-index strict subsequence, and one actual law. The hypotheses allow a different
readiness time for every true label, and even `cert` itself need only hold eventually.
`hcount` need not admit a measurable choice of constant; `Fail` need not be measurable. -/
theorem exists_row_limit_of_failure
    (hdom : ∀ z ∈ W.domain, |z.2| + O.M * |z.1| < 1 ∧ |z.1| < A)
    (hr : ∀ n, 0 < R n) (hlarge : Tendsto R atTop atTop)
    (hcount : ∀ᵐ x ∂(P : Measure Ω), ∃ b : ℝ, ∀ᶠ n in atTop, ((O.layout.slab x (R n)).card : ℝ) / R n ≤ b)
    (hsmall : ∀ᵐ x ∂(P : Measure Ω), Tendsto (fun n => ((V.bad n x).card : ℝ) / R n) atTop (𝓝 0))
    (hgeom : ∀ᵐ x ∂(P : Measure Ω), ∀ᶠ n in atTop, x ∈ V.geometry n)
    (hkeep : ∀ i, ∀ᵐ x ∂(P : Measure Ω), i ∈ O.layout.line x → ∀ᶠ n in atTop, i ∈ V.keep n x)
    {Fail : Ω → Prop} (hnon : ¬∀ᵐ x ∂(P : Measure Ω), ¬ Fail x)
    (hwit : ∀ᵐ x ∂(P : Measure Ω), Fail x → ∃ T : Finset ℕ, ↑T ⊆ O.layout.line x ∧ ∀ᶠ n in atTop, cert n x T) :
    ∃ (C : ℕ) (δ : ℕ → ℝ) (φ : ℕ → ℕ) (μ : ProbabilityMeasure (State W Ω (H C) (Mark ℕ (D C)))),
      0 < C ∧ (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ n x, ((V.charged C n (δ n) x).card : ℝ) ≤ δ n * R n) ∧
      IsRowLimit O W (p.source C δ) R φ μ ∧
      Tendsto (fun n => P.map (p.source C δ (φ n)).measurable_h.aemeasurable) atTop
        (𝓝 (μ.map (measurable_fst.comp measurable_snd).aemeasurable)) ∧
      0 < (μ.map (measurable_fst.comp measurable_snd).aemeasurable : Measure (H C)).real (p.success C) := by
  obtain ⟨δ,α,hd,hδ,hα,hpass⟩ := V.budget hr hsmall
  let ready N x := ∃ T : Finset ℕ, ↑T ⊆ O.layout.line x ∧ ∀ n ≥ N, cert n x T
  obtain ⟨N,hN⟩ : ∃ N, ¬∀ᵐ x ∂(P : Measure Ω), ¬ready N x := by
    by_contra! h
    apply hnon
    filter_upwards [hwit,ae_all_iff.mpr h] with x hx hn hf
    obtain ⟨T,hT,ht⟩ := hx hf
    obtain ⟨N,hN⟩ := eventually_atTop.mp ht
    exact hn N ⟨T,hT,hN⟩
  let gate k j := {x | N ≤ α j ∧ x ∈ V.gate (k+1) (α j) (δ (α j))}
  have cover : ∀ᵐ x ∂(P : Measure Ω), ∃ k, ∀ᶠ j in atTop, x ∈ gate k j := by
    filter_upwards [hcount,hpass,hgeom] with x hc hb hg
    obtain ⟨b,hb'⟩ := hc
    obtain ⟨k,hk⟩ := exists_nat_ge b
    refine ⟨k,?_⟩
    filter_upwards [hα.tendsto_atTop.eventually_ge_atTop N,hb,hα.tendsto_atTop.eventually hg,
      hα.tendsto_atTop.eventually hb'] with j hN' hj hgeom' hc'
    exact ⟨hN',hgeom',(div_le_iff₀ (hr _)).mp (hc'.trans (hk.trans (by exact_mod_cast Nat.le_succ k))),hj⟩
  obtain ⟨k,β,μ,hβ,hpos⟩ := E101OrdinaryDefect1.exists_row_limit_of_failure O W (fun k => D (k+1))
    (fun k j => p.source (k+1) δ (α j)) hdom (fun j => hr (α j)) (hlarge.comp hα.tendsto_atTop)
    (hδ.comp hα.tendsto_atTop) (fun k j => V.charged (k+1) (α j) (δ (α j))) (fun _ _ => V.measurable_charged ..)
    (fun _ j => .of_forall fun x => V.charged_le _ _ (hd _).le (hr (α j)).le x)
    (fun k j => .of_forall (p.source_rows (k+1) (α j) δ)) (fun k => p.success (k+1)) (fun k => p.clopen (k+1))
    gate (fun j => V.keep (α j)) cover ((ae_all_iff.mpr hkeep).mono fun _ hx i hi => hα.tendsto_atTop.eventually (hx i hi)) hN
    (.of_forall fun x ⟨T,hT,ht⟩ => ⟨T,hT,fun k j hkeep' ⟨hn,hg⟩ =>
      (p.on_gate hg).1.symm ▸ p.detect (k+1) (α j) _ ⟨x,hg⟩ T (ht _ hn) hkeep'⟩)
  have h : IsRowLimit O W (p.source (k+1) δ) R (α ∘ β) μ :=
    ⟨hα.comp hβ.strict,hβ.weak,hβ.base,hβ.stationary,hβ.baseSiteLaw,hβ.passiveLaw,hβ.rows⟩
  exact ⟨k+1,δ,α ∘ β,μ,Nat.succ_pos _,hd,hδ,fun n x => V.charged_le _ _ (hd n).le (hr n).le x,
    h,E101OrdinaryDefect1.screen_converges O h,hpos⟩

end Ordinary
end E101WindowSignal1
