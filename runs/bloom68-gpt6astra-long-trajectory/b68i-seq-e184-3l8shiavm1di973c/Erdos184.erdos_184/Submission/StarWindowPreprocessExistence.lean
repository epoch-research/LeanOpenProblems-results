import Submission.StarWindowPreprocessExperiment

/-! # Raw full stars → positive actual experiment outcome → complete candidate

The candidate decoded here uses THE sample, THE returned family, and THE color
assignment in the supported successful outcome of the full experiment. It does
not select a second family or a second color after proving positive probability.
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
variable {G : SimpleGraph V} [DecidableRel G.Adj] {Ω P : Finset V} {D : ScaleData}
variable (T : Gates D)

namespace Experiment
variable (E : Experiment G Ω P D)

/-- No choice: copy the actual successful color and its frozen returned family
into the complete geometric/numerical output record. -/
def candidateOfColor (a : E.SamplePrefix) (r : E.ReturnPrefix T a)
    (color : E.ColorOutcome T a r) (hc : E.ColorPass T a r color) : Candidate G Ω P D T := by
  let Q := E.preparation
  let z := a.val
  let C := E.returned T a r
  have hz : 0 < (StarWindowSample.law (anchors G Q)).weight z := a.property.1
  have hpass : Passing G D Q z := a.property.2
  have hsmall : ((selectedSet z).card : ℝ) < D.N := by
    have hn := N_pos T
    have hu := hpass.size_upper
    norm_num [p] at hu
    linarith
  have hnonempty : (selectedSet z).Nonempty := by
    apply Finset.card_pos.mp
    have hpos : 0 < ((selectedSet z).card : ℝ) :=
      lt_of_lt_of_le (by positivity [p_pos,N_pos T]) hpass.size_lower
    exact_mod_cast hpos
  have hproperS : selectedSet z ≠ Finset.univ := by
    intro he
    have hs : ((selectedSet z).card : ℝ) < Ω.card := by simpa only [E.order] using hsmall
    have hΩ : Ω.card ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
    rw [he] at hs
    exact (not_lt_of_ge (by exact_mod_cast hΩ)) hs
  exact {
    preparation := Q
    sample := z
    sample_positive := hz
    passing := hpass
    selected_eligible := (selected_subset _ z hz).trans (anchors_subset G Q)
    selected_nonempty := hnonempty
    selected_proper := hproperS
    selected_small := hsmall
    returned := C
    color := color
    color_positive := hc.1
    proper := hc.2.1
    palette := hc.2.2.1
    diets := hc.2.2.2
    source_tariff := C.source_tariff T E.order E.eligible_subset E.closed hz hpass
    omission_bill := C.omission_bill E.eligible_subset E.closed hz hpass
    incidence_identity := C.omission_incidence
    reference_minimum := reference_minimum G Q hpass
    reference_gap := reference_gap G Q hpass
    reference_connected := by
      intro i
      letI : Nonempty (RefVertex G Q z i) := (hpass.cores i).2.nonempty
      exact (reference_gap G Q hpass i).connected (reference G Q z i) T.lambdaStar_pos }

/-- Decoding never draws a replacement sample, return history, or color. -/
def candidate (x : E.Outcome T) (hs : E.Success T x) : Candidate G Ω P D T := by
  rcases x with ⟨z,x⟩
  cases x with
  | none => exact False.elim hs
  | some x =>
    rcases x with ⟨a,r,x⟩
    cases x with
    | none => exact False.elim hs
    | some x => exact E.candidateOfColor T a x.1 x.2 hs

/-- The tags preserve the ACTUAL original sample and return histories. All
three positivity facts refer to the original laws, not conditioned marginals. -/
lemma successful_provenance (z : V → Bool) (a : E.SamplePrefix) (r : E.ReturnOutcome T a)
    (b : E.ReturnPrefix T a) (color : E.ColorOutcome T a b)
    (hx : 0 < (E.law T).weight (z,some ⟨a,(r,some ⟨b,color⟩)⟩)) :
    z = a.val ∧ r = b.val ∧ 0 < E.originalLaw.weight z ∧
      0 < (E.returnLaw T a).weight r ∧ 0 < (E.colorLaw T a b).weight color := by
  have h1 := stopped_some_support E.OriginalPass (E.SuffixOutcome T) E.originalLaw (E.suffixLaw T)
    z ⟨a,(r,some ⟨b,color⟩)⟩ hx
  have h2 := stopped_some_support (E.ReturnPass T a) (E.ColorOutcome T a) (E.returnLaw T a)
    (E.colorLaw T a) r ⟨b,color⟩ h1.2.2
  exact ⟨h1.1,h2.1,h1.2.1,h2.2.1,h2.2.2⟩

lemma candidate_sample (x : E.Outcome T) (hx : 0 < (E.law T).weight x) (hs : E.Success T x) :
    (E.candidate T x hs).sample = x.1 := by
  rcases x with ⟨z,x⟩
  cases x with
  | none => exact False.elim hs
  | some x =>
    rcases x with ⟨a,r,x⟩
    cases x with
    | none => exact False.elim hs
    | some x =>
      rcases x with ⟨b,color⟩
      exact (E.successful_provenance T z a r b color hx).1.symm

/-- The actual decoded family is definitionally the physical return table of
the sampled passing histories; it is not an independent existential witness. -/
lemma candidate_returned (z : V → Bool) (a : E.SamplePrefix) (r : E.ReturnOutcome T a)
    (b : E.ReturnPrefix T a) (color : E.ColorOutcome T a b)
    (hs : E.Success T (z,some ⟨a,(r,some ⟨b,color⟩)⟩)) :
    (E.candidate T (z,some ⟨a,(r,some ⟨b,color⟩)⟩) hs).returned = E.returned T a b := rfl

lemma candidate_color (z : V → Bool) (a : E.SamplePrefix) (r : E.ReturnOutcome T a)
    (b : E.ReturnPrefix T a) (color : E.ColorOutcome T a b)
    (hs : E.Success T (z,some ⟨a,(r,some ⟨b,color⟩)⟩)) :
    (E.candidate T (z,some ⟨a,(r,some ⟨b,color⟩)⟩) hs).color = color := rfl
end Experiment

/-- A concrete successful outcome in the original three-stage finite
experiment. `candidate` below is decoded from this very outcome. -/
structure SuccessfulExperiment (G : SimpleGraph V) [DecidableRel G.Adj] (Ω P : Finset V)
    (D : ScaleData) (T : Gates D) where
  experiment : Experiment G Ω P D
  outcome : experiment.Outcome T
  positive : 0 < (experiment.law T).weight outcome
  success : experiment.Success T outcome

namespace SuccessfulExperiment
variable {T} (W : SuccessfulExperiment G Ω P D T)
abbrev candidate : Candidate G Ω P D T := W.experiment.candidate T W.outcome W.success
lemma candidate_sample : W.candidate.sample = W.outcome.1 :=
  W.experiment.candidate_sample T W.outcome W.positive W.success
lemma failure_bound : (W.experiment.law T).prob (fun x => ¬W.experiment.Success T x) ≤ D.preprocessingFailure :=
  W.experiment.failure T
lemma success_probability : 1 - D.preprocessingFailure ≤ (W.experiment.law T).prob (W.experiment.Success T) :=
  W.experiment.success_probability T
end SuccessfulExperiment

/-- RAW GRAPH DATA → one supported passing outcome of the FULL actual finite
experiment. This theorem makes no ambient connectedness assumption. -/
theorem exists_successful_experiment (G : SimpleGraph V) [DecidableRel G.Adj]
    (Ω P : Finset V) (D : ScaleData) (T : Gates D)
    (hN : Ω.card = D.N) (hPne : P.Nonempty) (hP : P ⊆ Ω)
    (hclosed : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω)
    (hdensity : (Ω.card : ℝ) / 4 ≤ P.card)
    (hdegree : ∀ v ∈ P, D.h ≤ (G.degree v : ℝ)) (heven : PhysicalGraph.EvenGraph G) :
    Nonempty (SuccessfulExperiment G Ω P D T) := by
  obtain ⟨Q⟩ := StarWindow.exists_retuned_fullStar_preparation G hPne hP hclosed
    (by linarith [T.h_two]) T.mass hdegree hdensity
  let E : Experiment G Ω P D := ⟨Q,hN,hP,hclosed,heven,hPne.choose⟩
  obtain ⟨x,hx,hs⟩ := E.exists_success T
  exact ⟨⟨E,x,hx,hs⟩⟩

/-- The unconditional candidate theorem DERIVED FROM the full actual-law
probability bound, not merely a conditional `OriginalTests` wrapper. -/
theorem exists_candidate_from_experiment (G : SimpleGraph V) [DecidableRel G.Adj]
    (Ω P : Finset V) (D : ScaleData) (T : Gates D)
    (hN : Ω.card = D.N) (hPne : P.Nonempty) (hP : P ⊆ Ω)
    (hclosed : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω)
    (hdensity : (Ω.card : ℝ) / 4 ≤ P.card)
    (hdegree : ∀ v ∈ P, D.h ≤ (G.degree v : ℝ)) (heven : PhysicalGraph.EvenGraph G) :
    Nonempty (Candidate G Ω P D T) := by
  obtain ⟨W⟩ := exists_successful_experiment G Ω P D T hN hPne hP hclosed hdensity hdegree heven
  exact ⟨W.candidate⟩
end StarWindowPreprocess
