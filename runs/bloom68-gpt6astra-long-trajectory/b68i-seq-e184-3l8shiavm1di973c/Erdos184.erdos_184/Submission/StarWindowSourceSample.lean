import Submission.StarWindowSourceExceptionalLaw

/-!
# Exact bridge from the ORIGINAL Bernoulli source sample to physical row tests

The selected finite set is read from the original Boolean assignment. Every
physical raw row count equals Owner P's real indicator sum. The prospective
normal/exceptional loads equal the weighted sums with the ORIGINAL selected
source coefficients, and the actual product law has the required source-tail
bounds. The sample is never conditioned on preparation, return, or color
success, and overlapping port rows are never declared independent.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowSource
open StarWindowAtom StarWindowReturn StarWindowBernoulli
variable {V H : Type*} [Fintype V] [DecidableEq V] [DecidableEq H]

def selectedSet (z : V → Bool) : Finset V := Finset.univ.filter fun v => z v = true

lemma selectedCount_eq_count (z : V → Bool) (K : Finset V) :
    (selectedCount (selectedSet z) K : ℝ) = count K z := by
  unfold selectedCount selectedSet count bit
  have he : K ∩ Finset.univ.filter (fun v => z v = true) = K.filter fun v => z v = true := by ext v; simp
  rw [he]
  simp

variable (G : SimpleGraph V) (A X : Finset V) (home : V → Option H)

lemma normalSelectedLoad_eq_weighted (z : V → Bool) (y : V) :
    normalSelectedLoad G A X (selectedSet z) home y =
      weighted (coefficient (externalAnchors G A home) (normalProspectivePorts G A X home y)) z := by
  rw [← prospective_eq_weighted]
  unfold normalSelectedLoad prospective
  apply Finset.sum_congr rfl
  intro x hx
  rw [selectedCount_eq_count]

lemma exceptionalSelectedLoad_eq_weighted (z : V → Bool) (i : H) (y : V) :
    exceptionalSelectedLoad G A X (selectedSet z) home i y =
      weighted (coefficient (exceptionalRow G A home i) (exceptionalProspectivePorts G A X home i y)) z := by
  rw [← prospective_eq_weighted]
  unfold exceptionalSelectedLoad prospective
  apply Finset.sum_congr rfl
  intro x hx
  rw [selectedCount_eq_count]

/-- Exact original-source product-law tail supplying the NORMAL passing test. -/
theorem normal_source_test_tail (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1)
    {p t : ℝ} (hp : 0 ≤ p) (ht : 0 < t) (hqp : ∀ v, q v ≤ p)
    (hexposure : ∀ v ∈ A, ((externalRow G home v).card : ℝ) ≤ t) {y : V} (hy : y ∈ A) (s : ℝ) :
    (sample q hq0 hq1).prob (fun z => 2 * (p * t) + (t / 32) * s < normalSelectedLoad G A X (selectedSet z) home y) ≤
      Real.exp (-s) := by
  simp_rw [normalSelectedLoad_eq_weighted]
  exact weighted_source_tail q hq0 hq1 _ (by positivity : (0 : ℝ) < t / 32)
    (normal_coefficient_bounds G A X home ht.le hexposure y)
    (normal_coefficient_mean G A X home hp hexposure q hq0 hq1 hqp hy) s

/-- The source-private prospective row uses the SAME original product law. -/
theorem exceptional_source_test_tail [Fintype H] (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1)
    {p t : ℝ} (hp : 0 ≤ p) (ht : 0 < t) (hqp : ∀ v, q v ≤ p)
    (hexposure : ∀ v ∈ A, ((externalRow G home v).card : ℝ) ≤ t) (i : H) {y : V} (hy : y ∈ A) (s : ℝ) :
    (sample q hq0 hq1).prob (fun z => 2 * (p * t) + (t / 32) * s < exceptionalSelectedLoad G A X (selectedSet z) home i y) ≤
      Real.exp (-s) := by
  simp_rw [exceptionalSelectedLoad_eq_weighted]
  exact weighted_source_tail q hq0 hq1 _ (by positivity : (0 : ℝ) < t / 32)
    (exceptional_coefficient_bounds G A X home ht.le hexposure i y)
    (exceptional_coefficient_mean G A X home hp hexposure q hq0 hq1 hqp i hy) s
end StarWindowSource
