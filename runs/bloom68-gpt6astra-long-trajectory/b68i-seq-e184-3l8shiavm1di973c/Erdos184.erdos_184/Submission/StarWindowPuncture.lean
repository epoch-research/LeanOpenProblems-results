import Submission.StarWindowPunctureLaw

/-!
# Audited small punctures: reservoir and initial-core constants

Reservoir spectral tolerance is `xi/4`, NEVER `xi/2`. With the unchanged
scalar row test, the harmonic loss is at most `(801/64) xi < 13 xi`.
Initial selection uses exactly `p=2^-40`, allowing independent p/zero sources.
The conclusions retain the full mask and every original reference degree.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
open scoped BigOperators Classical
open StarWindow StarWindowMask StarWindowBernoulli StarWindowFiniteKernel FiniteLaw
noncomputable section
namespace StarWindowPuncture
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Exact arithmetic behind the corrected reservoir spectral tolerance. -/
lemma reservoir_loss (xi : ℝ) :
    2 * (2 * xi + xi / 4) + 4 * ((2 + 1 / 256) * xi) = (801 / 64 : ℝ) * xi := by ring

/-- Fixed small-probability puncture under the ACTUAL independent product law.
All original row and full-mask data remain available alongside the survivor event. -/
theorem reservoir_puncture_failure
    (hconn : G.Connected) {d gamma xi s : ℝ}
    (hd : 0 < d) (hgamma : 0 < gamma)
    (hdegree : ∀ v, d ≤ (G.degree v : ℝ)) (hgap : HasGap G gamma)
    (hxi : 0 < xi) (hxiSmall : xi < 1 / 256) (hs : 0 ≤ s) (hscalar : s / d ≤ xi / 256) :
    (sample (fun _ : V => xi) (fun _ => hxi.le) (fun _ => by linarith)).prob (fun x => ¬ (
      MaskControl G (selected x) ((9 / 4) * xi) ((2 + 1 / 256) * xi) ∧
      Good G (selected x) ((1 - 13 * xi) * gamma) (1 - 13 * xi))) ≤
      (Fintype.card V : ℝ) * Psi (Fintype.card V) (2 / gamma + 4 / d) (xi / 4) +
        (Fintype.card V : ℝ) * Real.exp (-s) := by
  have hrho : 2 * xi + s / d < 1 := by linarith
  have hloss : 0 ≤ 1 - 2 * (2 * xi + xi / 4) - 4 * (2 * xi + s / d) := by linarith
  have ht := independent_puncture_failure_conservative G hconn hd hgamma hdegree hgap
    (fun _ : V => xi) (fun _ => hxi.le) (fun _ => by linarith)
    hxi.le (by linarith) (fun _ => le_rfl) (by positivity : 0 < xi / 4) hs hrho hloss
  apply (prob_mono _ (fun x hx => ?_)).trans ht
  intro hgood
  apply hx
  refine ⟨hgood.1.mono G (by linarith) (by linarith), hgood.2.mono G ?_ ?_⟩
  · apply mul_le_mul_of_nonneg_right _ hgamma.le
    linarith
  · linarith

/-- Uniform per-stage reservoir interface, with the exact NEW local M6 risk.
The caller may charge 512 such one-stage failures, but no 256-stage composition
or independence of complementary halves is assumed here. -/
theorem reservoir_puncture_failure_uniform
    (hconn : G.Connected) {N g xi s : ℝ} (hg : 0 < g)
    (horder : (Fintype.card V : ℝ) ≤ N)
    (hdegree : ∀ v, g / (2 ^ 14 : ℝ) ≤ (G.degree v : ℝ))
    (hgap : HasGap G (g / (2 ^ 14 : ℝ)))
    (hxi : 0 < xi) (hxiSmall : xi < 1 / 256) (hs : 0 ≤ s)
    (hscalar : s / (g / (2 ^ 14 : ℝ)) ≤ xi / 256) :
    (sample (fun _ : V => xi) (fun _ => hxi.le) (fun _ => by linarith)).prob (fun x => ¬ (
      MaskControl G (selected x) ((9 / 4) * xi) ((2 + 1 / 256) * xi) ∧
      Good G (selected x) ((1 - 13 * xi) * (g / (2 ^ 14 : ℝ))) (1 - 13 * xi))) ≤
      N * Psi N (6 * (2 ^ 14 : ℝ) / g) (xi / 4) + N * Real.exp (-s) := by
  have ht := reservoir_puncture_failure G hconn (by positivity) (by positivity)
    hdegree hgap hxi hxiSmall hs hscalar
  have he : 2 / (g / (2 ^ 14 : ℝ)) + 4 / (g / (2 ^ 14 : ℝ)) = 6 * (2 ^ 14 : ℝ) / g := by
    ring
  rw [he] at ht
  apply ht.trans
  apply add_le_add
  · exact mul_le_mul horder (Psi_mono_A (Nat.cast_nonneg _) horder)
      (Psi_nonneg (Nat.cast_nonneg _)) ((Nat.cast_nonneg _).trans horder)
  · exact mul_le_mul_of_nonneg_right horder (Real.exp_pos _).le

/-- If the two displayed NUMERIC one-stage terms are small, an actual positive-
support good puncture exists. This is a theorem, not a cutoff/existence field. -/
theorem exists_reservoir_puncture
    (hconn : G.Connected) {d gamma xi s : ℝ}
    (hd : 0 < d) (hgamma : 0 < gamma)
    (hdegree : ∀ v, d ≤ (G.degree v : ℝ)) (hgap : HasGap G gamma)
    (hxi : 0 < xi) (hxiSmall : xi < 1 / 256) (hs : 0 ≤ s) (hscalar : s / d ≤ xi / 256)
    (hnumeric : (Fintype.card V : ℝ) * Psi (Fintype.card V) (2 / gamma + 4 / d) (xi / 4) +
      (Fintype.card V : ℝ) * Real.exp (-s) < 1) :
    ∃ x : V → Bool,
      0 < (sample (fun _ : V => xi) (fun _ => hxi.le) (fun _ => by linarith)).weight x ∧
      MaskControl G (selected x) ((9 / 4) * xi) ((2 + 1 / 256) * xi) ∧
      Good G (selected x) ((1 - 13 * xi) * gamma) (1 - 13 * xi) := by
  have h := exists_positive_outside _ _
    ((reservoir_puncture_failure G hconn hd hgamma hdegree hgap hxi hxiSmall hs hscalar).trans_lt hnumeric)
  simpa only [not_not] using h

/-- The original fixed selection density, not a retuned construction parameter. -/
def initialP : ℝ := 1 / (2 ^ 40 : ℝ)

lemma initialP_pos : 0 < initialP := by norm_num [initialP]
lemma initialP_le_one : initialP ≤ 1 := by norm_num [initialP]
lemma initial_loss_lt_half : 15 * initialP < 1 / 2 := by norm_num [initialP]

/-- Initial half-gap and half-original-degree retention; all source probabilities
may vary independently in [0,p], so in particular p/zero sampling is allowed. -/
theorem initial_puncture_failure
    (hconn : G.Connected) {d gamma s : ℝ} (hd : 0 < d) (hgamma : 0 < gamma)
    (hdegree : ∀ v, d ≤ (G.degree v : ℝ)) (hgap : HasGap G gamma)
    (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq : ∀ v, q v ≤ initialP)
    (hs : 0 ≤ s) (hscalar : s / d ≤ initialP / 2) :
    (sample q hq0 (fun v => (hq v).trans initialP_le_one)).prob (fun x => ¬ (
      MaskControl G (selected x) (5 * initialP / 2) (5 * initialP / 2) ∧
      Good G (selected x) (gamma / 2) (1 / 2))) ≤
      (Fintype.card V : ℝ) * Psi (Fintype.card V) (2 / gamma + 4 / d) (initialP / 2) +
        (Fintype.card V : ℝ) * Real.exp (-s) := by
  have hp := initialP_pos
  have hsmall := initial_loss_lt_half
  have hrho : 2 * initialP + s / d < 1 := by linarith
  have hloss : 0 ≤ 1 - 2 * (2 * initialP + initialP / 2) - 4 * (2 * initialP + s / d) := by linarith
  have ht := independent_puncture_failure_conservative G hconn hd hgamma hdegree hgap
    q hq0 (fun v => (hq v).trans initialP_le_one) hp.le initialP_le_one hq
    (by positivity : 0 < initialP / 2) hs hrho hloss
  apply (prob_mono _ (fun x hx => ?_)).trans ht
  intro hgood
  apply hx
  refine ⟨hgood.1.mono G (by linarith) (by linarith), hgood.2.mono G ?_ ?_⟩
  · have hfactor : 1 / 2 ≤ 1 - 2 * (2 * initialP + initialP / 2) - 4 * (2 * initialP + s / d) := by linarith
    have h := mul_le_mul_of_nonneg_right hfactor hgamma.le
    nlinarith
  · linarith

/-- The actual p/zero initial sampling probabilities on original labels. -/
def initialProb (eligible : Finset V) (v : V) : ℝ := if v ∈ eligible then initialP else 0

lemma initialProb_nonneg (eligible : Finset V) (v : V) : 0 ≤ initialProb eligible v := by
  unfold initialProb
  split_ifs <;> first | exact initialP_pos.le | exact le_rfl

lemma initialProb_le (eligible : Finset V) (v : V) : initialProb eligible v ≤ initialP := by
  unfold initialProb
  split_ifs <;> first | exact initialP_pos.le | exact le_rfl

/-- Zero-probability labels are never silently discarded: they are PROVED absent
on support of the original product sample. -/
lemma initial_selected_subset (eligible : Finset V) (x : V → Bool)
    (hx : 0 < (sample (initialProb eligible) (initialProb_nonneg eligible)
      (fun v => (initialProb_le eligible v).trans initialP_le_one)).weight x) :
    selected x ⊆ eligible := by
  intro v hv
  by_contra hn
  have hzero : initialProb eligible v = 0 := by simp [initialProb, hn]
  have h := zero_source_absent (initialProb eligible) (initialProb_nonneg eligible)
    (fun v => (initialProb_le eligible v).trans initialP_le_one) v hzero x hx
  have ht := (mem_selected x v).mp hv
  simp [h] at ht

/-- Complete initial p/zero event, including eligibility, measured BEFORE any
conditioning on cardinality, returned lists, or later coloring success. -/
theorem initial_eligible_puncture_failure
    (hconn : G.Connected) {d gamma s : ℝ} (hd : 0 < d) (hgamma : 0 < gamma)
    (hdegree : ∀ v, d ≤ (G.degree v : ℝ)) (hgap : HasGap G gamma)
    (eligible : Finset V) (hs : 0 ≤ s) (hscalar : s / d ≤ initialP / 2) :
    (sample (initialProb eligible) (initialProb_nonneg eligible)
      (fun v => (initialProb_le eligible v).trans initialP_le_one)).prob (fun x => ¬ (
      selected x ⊆ eligible ∧
      MaskControl G (selected x) (5 * initialP / 2) (5 * initialP / 2) ∧
      Good G (selected x) (gamma / 2) (1 / 2))) ≤
      (Fintype.card V : ℝ) * Psi (Fintype.card V) (2 / gamma + 4 / d) (initialP / 2) +
        (Fintype.card V : ℝ) * Real.exp (-s) := by
  apply (prob_mono_support _ (fun x hx hbad => ?_)).trans
    (initial_puncture_failure G hconn hd hgamma hdegree hgap (initialProb eligible)
      (initialProb_nonneg eligible) (initialProb_le eligible) hs hscalar)
  intro hgood
  exact hbad ⟨initial_selected_subset eligible x hx, hgood⟩

end StarWindowPuncture
