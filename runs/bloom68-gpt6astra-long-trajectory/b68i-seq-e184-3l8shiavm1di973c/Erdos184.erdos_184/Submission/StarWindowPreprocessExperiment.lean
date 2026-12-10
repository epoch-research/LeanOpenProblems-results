import Submission.StarWindowPreprocessCandidate
import Submission.StarWindowPreprocessReturnLaw
import Submission.StarWindowSampleStopped

/-! # One actual finite preprocessing experiment

Original p/zero product → actual normal and exceptional return histories →
actual `lsmwKernel` of the returned family computed from those histories.

The two stopped kernels preserve failed-prefix mass, rather than conditioning
on success. Their successful-prefix subtypes only index finite continuation
spaces. The graph-specific tower calculation charges the exact original P6,
selected tails, bad-row Markov, return tails, and full four-label C6 budgets.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
open scoped BigOperators Classical
noncomputable section
namespace StarWindowPreprocess
open FiniteLaw StarWindowFiniteKernel
open StarWindowAtom StarWindowAtom.Prepared StarWindowSource StarWindowColor StarWindowReturn
open StarWindowSample StarWindowCutoff
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (Ω P : Finset V) (D : ScaleData) (T : Gates D)

/-- Only raw graph hypotheses and a prepared full-star frame. In particular,
there is NO sample, return-load, color, routing, or packing hypothesis. -/
structure Experiment where
  preparation : StarWindow.ScaledFullStarPreparation G Ω P D.h StarWindow.plannedRetuning
  order : Ω.card = D.N
  eligible_subset : P ⊆ Ω
  closed : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω
  even : PhysicalGraph.EvenGraph G
  fallback : V

namespace Experiment
variable {G Ω P D} (E : Experiment G Ω P D)

abbrev originalLaw := StarWindowSample.law (anchors G E.preparation)
def OriginalPass (z : V → Bool) : Prop := 0 < E.originalLaw.weight z ∧ Passing G D E.preparation z
abbrev SamplePrefix := {z : V → Bool // E.OriginalPass z}

/-- A choice from an atomization EXISTENCE theorem; it depends only on the
original prefix, never on a return or color history. -/
def atoms (a : E.SamplePrefix) : OriginalAtoms G D E.preparation a.val :=
  Classical.choice (exists_original_atoms G D E.preparation T E.order E.eligible_subset E.closed E.even
    a.val a.property.1 a.property.2)

theorem hosted (a : E.SamplePrefix) : ∀ v ∈ selectedSet a.val, ∃ j, home G E.preparation v = some j :=
  fun _v hv => anchor_hosted G E.preparation (selected_subset _ a.val a.property.1 hv)

abbrev ReturnOutcome (a : E.SamplePrefix) := ReturnExperiment.Outcome G D E.preparation a.val (E.atoms T a)

def returnLaw (a : E.SamplePrefix) : Distribution (E.ReturnOutcome T a) :=
  ReturnExperiment.returnLaw G D E.preparation a.val (E.atoms T a) (E.hosted a) E.fallback

def ReturnPass (a : E.SamplePrefix) (r : E.ReturnOutcome T a) : Prop :=
  ReturnExperiment.Pass G D E.preparation a.val (E.atoms T a) (E.hosted a) E.fallback r
abbrev ReturnPrefix (a : E.SamplePrefix) := {r : E.ReturnOutcome T a // E.ReturnPass T a r}

/-- Literal returned family of the two sampled histories, frozen before colors. -/
def returned (a : E.SamplePrefix) (r : E.ReturnPrefix T a) : Returned G D E.preparation a.val :=
  ReturnExperiment.output G D E.preparation a.val (E.atoms T a) (E.hosted a) E.fallback
    (originalTests G D E.preparation T E.order E.eligible_subset E.closed a.val a.property.1 a.property.2)
    r.val r.property

abbrev ColorOutcome (a : E.SamplePrefix) (r : E.ReturnPrefix T a) := (E.returned T a r).ColorHistory

def colorLaw (a : E.SamplePrefix) (r : E.ReturnPrefix T a) : Distribution (E.ColorOutcome T a r) :=
  (E.returned T a r).colorLaw T.q_pos

/-- All color tests, including properness and positive actual-law support. -/
def ColorPass (a : E.SamplePrefix) (r : E.ReturnPrefix T a) (color : E.ColorOutcome T a r) : Prop :=
  0 < (E.colorLaw T a r).weight color ∧
  Proper (E.returned T a r).family.paths color ∧
  (∀ j, color j ∈ StarWindowColor.palette (hostOrder (home G E.preparation)) D.q ((E.returned T a r).family.block j)) ∧
  (E.returned T a r).ColorPass color

abbrev SuffixOutcome (a : E.SamplePrefix) :=
  E.ReturnOutcome T a × Option ((r : E.ReturnPrefix T a) × E.ColorOutcome T a r)

def suffixLaw (a : E.SamplePrefix) : Distribution (E.SuffixOutcome T a) :=
  stoppedLaw (E.ReturnPass T a) (E.ColorOutcome T a) (E.returnLaw T a) (E.colorLaw T a)

def SuffixPass (a : E.SamplePrefix) (x : E.SuffixOutcome T a) : Prop :=
  optionalPass (E.ReturnPass T a) (E.ColorOutcome T a) (E.ColorPass T a) x.2

abbrev Outcome := (V → Bool) × Option ((a : E.SamplePrefix) × E.SuffixOutcome T a)

def law : Distribution (E.Outcome T) :=
  stoppedLaw E.OriginalPass (E.SuffixOutcome T) E.originalLaw (E.suffixLaw T)

def Success (x : E.Outcome T) : Prop :=
  optionalPass E.OriginalPass (E.SuffixOutcome T) (E.SuffixPass T) x.2

/-- The complete original Boolean assignment is retained under its ORIGINAL
product marginal, even when later tests fail. -/
lemma original_marginal (Pz : (V → Bool) → Prop) :
    (E.law T).prob (fun x => Pz x.1) = E.originalLaw.prob Pz :=
  stopped_original_marginal E.OriginalPass (E.SuffixOutcome T) E.originalLaw (E.suffixLaw T) Pz

/-- At a fixed original prefix, both return histories have exactly their
original joint law, even when color diets subsequently fail. -/
lemma return_marginal (a : E.SamplePrefix) (Pr : E.ReturnOutcome T a → Prop) :
    (E.suffixLaw T a).prob (fun x => Pr x.1) = (E.returnLaw T a).prob Pr :=
  stopped_original_marginal (E.ReturnPass T a) (E.ColorOutcome T a) (E.returnLaw T a) (E.colorLaw T a) Pr

/-- On a passing return prefix the continuation is the actual frozen-family
color law, only tagged; there is no success renormalization. -/
lemma color_kernel_exact (a : E.SamplePrefix) (r : E.ReturnPrefix T a) :
    stoppedKernel (E.ReturnPass T a) (E.ColorOutcome T a) (E.colorLaw T a) r.val =
      ((E.returned T a r).colorLaw T.q_pos).map (fun color => some ⟨r,color⟩) :=
  stopped_kernel_passing (E.ReturnPass T a) (E.ColorOutcome T a) (E.colorLaw T a) r.val r.property

include T in
lemma original_failure : E.originalLaw.prob (fun z => ¬E.OriginalPass z) ≤ failureBudget D := by
  rw [show (fun z => ¬E.OriginalPass z) = (fun z => ¬(0 < E.originalLaw.weight z ∧ Passing G D E.preparation z)) from rfl,
    supported_failure]
  exact StarWindowSample.original_failure G D E.preparation T E.order E.eligible_subset E.closed

lemma return_failure (a : E.SamplePrefix) :
    (E.returnLaw T a).prob (fun r => ¬E.ReturnPass T a r) ≤ 2 * (D.N : ℝ) * Real.exp (-D.s) :=
  ReturnExperiment.failure G D E.preparation a.val (E.atoms T a) (E.hosted a) E.fallback
    (originalTests G D E.preparation T E.order E.eligible_subset E.closed a.val a.property.1 a.property.2)
    (anchors_order G D E.preparation E.order E.eligible_subset)

lemma color_failure (a : E.SamplePrefix) (r : E.ReturnPrefix T a) :
    (E.colorLaw T a r).prob (fun color => ¬E.ColorPass T a r color) ≤
      D.C6 + 34 * (D.N : ℝ)^2 * Real.exp (-D.s) := by
  let C := E.returned T a r
  have hm : (E.colorLaw T a r).prob (fun color => ¬E.ColorPass T a r color) ≤
      (C.colorLaw T.q_pos).prob (fun color => ¬C.ColorPass color) := by
    apply prob_mono_support
    intro color hc hn hpass
    apply hn
    exact ⟨hc,C.proper_supported T E.order E.eligible_subset E.closed a.property.1 a.property.2 color hc,
      C.palette_supported T E.order E.eligible_subset E.closed a.property.1 a.property.2 color hc,hpass⟩
  exact hm.trans (C.all_color_failure T E.order E.eligible_subset E.closed a.property.1 a.property.2)

lemma suffix_failure (a : E.SamplePrefix) :
    (E.suffixLaw T a).prob (fun x => ¬E.SuffixPass T a x) ≤
      2 * (D.N : ℝ) * Real.exp (-D.s) + (D.C6 + 34 * (D.N : ℝ)^2 * Real.exp (-D.s)) := by
  have he : 0 ≤ D.C6 + 34 * (D.N : ℝ)^2 * Real.exp (-D.s) := by
    have hc := D.C6_nonneg
    positivity
  exact (stopped_failure_le (E.ReturnPass T a) (E.ColorOutcome T a) (E.returnLaw T a)
    (E.colorLaw T a) (E.ColorPass T a) he (fun r _ => E.color_failure T a r)).trans
      (add_le_add (E.return_failure T a) le_rfl)

/-- FULL graph-specific composition of the actual laws. No marginal sampled
conditioned on future success appears anywhere in this statement or proof. -/
theorem failure : (E.law T).prob (fun x => ¬E.Success T x) ≤ D.preprocessingFailure := by
  have hc : 0 ≤ D.C6 := D.C6_nonneg
  have he : 0 ≤ 2 * (D.N : ℝ) * Real.exp (-D.s) + (D.C6 + 34 * (D.N : ℝ)^2 * Real.exp (-D.s)) := by positivity
  have ht := stopped_failure_le E.OriginalPass (E.SuffixOutcome T) E.originalLaw (E.suffixLaw T)
    (E.SuffixPass T) he (fun a _ => E.suffix_failure T a)
  have ho := add_le_add (E.original_failure T)
    (le_refl (2 * (D.N : ℝ) * Real.exp (-D.s) + (D.C6 + 34 * (D.N : ℝ)^2 * Real.exp (-D.s))))
  exact ht.trans (ho.trans (by simpa only [add_assoc] using complete_preprocessing_budget D))

theorem failure_lt_quarter : (E.law T).prob (fun x => ¬E.Success T x) < 1/4 :=
  (E.failure T).trans_lt T.preprocessing_probability

theorem success_probability : 1 - D.preprocessingFailure ≤ (E.law T).prob (E.Success T) := by
  have hf := E.failure T
  rw [prob_compl] at hf
  linarith

theorem exists_success : ∃ x : E.Outcome T, 0 < (E.law T).weight x ∧ E.Success T x := by
  obtain ⟨x,hx,hs⟩ := exists_positive_outside (E.law T) (fun x => ¬E.Success T x)
    ((E.failure_lt_quarter T).trans (by norm_num))
  exact ⟨x,hx,not_not.mp hs⟩
end Experiment
end StarWindowPreprocess
