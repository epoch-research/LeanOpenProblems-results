import Submission.DefectGate1
import Submission.OrdinaryMacro1

/-! # Positive flagged macro limits from unrestricted pathwise tangent failure

This consumes the actual f558 ordinary model and f638 row-limit producer. All
source choices are made before taking a limit, and there is no assumption of
measurability of the event that an unrestricted (potentially wild) tangent
exists. Countably many gates cover the base, so a sample-dependent bounded
roster constant is allowed. The factor over the frozen screen is the *same*
weak limit of the literal source screen laws used in the local row theorem.
-/

noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal
open Erdos101.Ordinary29 (OrdinaryModel)
open E101RosterSelect1 (Mark)
open E101MacroReroot1 (Source Window State Plane law)
open E101OrdinaryMacro1 (SourceRows IsRowLimit)
namespace E101OrdinaryDefect1

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Plane Ω]
variable [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω]
variable {P : ProbabilityMeasure Ω} (O : OrdinaryModel (AddMonoidHom.id Plane) (P : Measure Ω))
variable {H : Type*} [MeasurableSpace H] [TopologicalSpace H] [MetrizableSpace H] [CompactSpace H] [BorelSpace H]

/-- The original source screen marginal, not a collection of conditional weak limits. -/
theorem screen_converges {D : ℝ} {W : Window} {S : ℕ → Source Ω H (Mark ℕ D)} {R : ℕ → ℝ}
    {φ : ℕ → ℕ} {μ : ProbabilityMeasure (State W Ω H (Mark ℕ D))} (h : IsRowLimit O W S R φ μ) :
    Tendsto (fun n => P.map (S (φ n)).measurable_h.aemeasurable) atTop
      (𝓝 (μ.map (measurable_fst.comp measurable_snd).aemeasurable)) := by
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.weak (continuous_fst.comp continuous_snd)
  apply ht.congr; intro n
  exact E101MacroReroot1.law_spectator ..

/-- A limit screen's clopen success event has at least the source lower bound, even
if stagewise successes were moving all over the original sample space. -/
theorem screen_lower_bound {D : ℝ} {W : Window} {S : ℕ → Source Ω H (Mark ℕ D)} {R : ℕ → ℝ}
    {φ : ℕ → ℕ} {μ : ProbabilityMeasure (State W Ω H (Mark ℕ D))} (h : IsRowLimit O W S R φ μ)
    {T : Set H} (hT : IsClopen T) {η : ℝ} (hη : ∀ᶠ n in atTop, η ≤ (P : Measure Ω).real ((S (φ n)).h ⁻¹' T)) :
    η ≤ (μ.map (measurable_fst.comp measurable_snd).aemeasurable : Measure H).real T := by
  let ν : ProbabilityMeasure H := μ.map (measurable_fst.comp measurable_snd).aemeasurable
  let νn (n) := P.map (S (φ n)).measurable_h.aemeasurable
  have hl : Tendsto (fun n => (νn n : Measure H) T) atTop (𝓝 ((ν : Measure H) T)) :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (screen_converges O h) (by simp [hT])
  have hl' := (ENNReal.tendsto_toReal (measure_ne_top (ν : Measure H) T)).comp hl
  apply ge_of_tendsto hl'
  filter_upwards [hη] with n hn
  change η ≤ (P.map (S (φ n)).measurable_h.aemeasurable : Measure H).real T
  simpa only [ProbabilityMeasure.toMeasure_map,map_measureReal_apply (S (φ n)).measurable_h hT.2.measurableSet] using hn

section Gates

variable (W : Window) {R δ : ℕ → ℝ} {A : ℝ}
variable (D : ℕ → ℝ) {Scr : ℕ → Type*} [∀ k, MeasurableSpace (Scr k)] [∀ k, TopologicalSpace (Scr k)]
  [∀ k, MetrizableSpace (Scr k)] [∀ k, CompactSpace (Scr k)] [∀ k, BorelSpace (Scr k)]
variable (S : (k : ℕ) → ℕ → Source Ω (Scr k) (Mark ℕ (D k)))

/-- Failure detected on a persistent finite witness produces a positive-flagged **actual**
stationary weak row law along one subsequence. `F` may quantify universally/negatively
over arbitrary arrays on infinite active label types. Finite `keep` rosters need not
be nested and no index witnessing failure has to be selected measurably. -/
theorem exists_row_limit_of_failure
    (hdom : ∀ z ∈ W.domain, |z.2| + O.M*|z.1| < 1 ∧ |z.1| < A)
    (hR : ∀ n, 0 < R n) (hLarge : Tendsto R atTop atTop) (hδ : Tendsto δ atTop (𝓝 0))
    (exc : ℕ → ℕ → Ω → Finset ℕ) (hB : ∀ k n, Measurable (exc k n))
    (hc : ∀ k n, ∀ᵐ x ∂(P : Measure Ω), ((exc k n x).card : ℝ) ≤ δ n*R n)
    (hs : ∀ k n, ∀ᵐ x ∂(P : Measure Ω), SourceRows O.layout x (R n) A (exc k n x) ((S k n).w x))
    (success : (k : ℕ) → Set (Scr k)) (hcl : ∀ k, IsClopen (success k))
    (gate : ℕ → ℕ → Set Ω) (keep : ℕ → Ω → Finset ℕ)
    (hcover : ∀ᵐ x ∂(P : Measure Ω), ∃ k, ∀ᶠ n in atTop, x ∈ gate k n)
    (hkeep : ∀ᵐ x ∂(P : Measure Ω), ∀ i ∈ O.layout.line x, ∀ᶠ n in atTop, i ∈ keep n x)
    {F : Ω → Prop} (hnon : ¬ ∀ᵐ x ∂(P : Measure Ω), ¬F x)
    (hfit : ∀ᵐ x ∂(P : Measure Ω), F x → ∃ V : Finset ℕ, ↑V ⊆ O.layout.line x ∧
      ∀ k n, V ⊆ keep n x → x ∈ gate k n → (S k n).h x ∈ success k) :
    ∃ (k : ℕ) (φ : ℕ → ℕ) (μ : ProbabilityMeasure (State W Ω (Scr k) (Mark ℕ (D k)))),
      IsRowLimit O W (S k) R φ μ ∧ 0 < (μ.map (measurable_fst.comp measurable_snd).aemeasurable : Measure (Scr k)).real (success k) := by
  let flag k n := (S k n).h ⁻¹' success k
  obtain ⟨k,η,hη,α,hα,hflag⟩ := E101DefectGate1.exists_positive_flag_of_rosters (flag := flag) hnon hcover hkeep hfit
  obtain ⟨β, μ, hβ⟩ := E101OrdinaryMacro1.exists_row_limit O W (S k ∘ α) hdom (fun n => hR (α n))
    (hLarge.comp hα.tendsto_atTop) (hδ.comp hα.tendsto_atTop) (exc k ∘ α) (fun n => hB _ _) (fun n => hc _ _) (fun n => hs _ _)
  have h : IsRowLimit O W (S k) R (α ∘ β) μ :=
    ⟨hα.comp hβ.strict,hβ.weak,hβ.base,hβ.stationary,hβ.baseSiteLaw,hβ.passiveLaw,hβ.rows⟩
  exact ⟨k,α ∘ β, μ,h,hη.trans_le (screen_lower_bound O h (hcl k) (Eventually.of_forall fun n => hflag (β n)))⟩

end Gates
end E101OrdinaryDefect1
