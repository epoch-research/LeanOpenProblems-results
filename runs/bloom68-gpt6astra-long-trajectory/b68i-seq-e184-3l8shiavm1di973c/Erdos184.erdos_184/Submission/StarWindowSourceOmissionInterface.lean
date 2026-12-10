import Submission.StarWindowSourceSample
import Submission.StarWindowAtomMixedDebt
import Submission.StarWindowReturnSelection

/-!
# Original-sample omission interface for Owner P

These bounds use the REAL original atom omissions computed by Owner A and the
EXACT `bit` / `rowDebt` variables of the already-proved Bernoulli producer.
Cross debt retains the ORIGINAL selected-center factor, preserving its extra
`p`. Normal port rows can be indexed by the actual closed support Ω (not an
unnecessarily larger ambient type); exceptional rows use X × SOURCE hosts.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowSource
open StarWindowAtom StarWindowReturn StarWindowBernoulli
variable {V H : Type*} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]
variable (G : SimpleGraph V) (A X : Finset V) (home : V → Option H)

lemma externalAnchors_empty_outside (Ω : Finset V)
    (hclosed : ∀ v ∈ A, ∀ w, G.Adj v w → w ∈ Ω) {x : V} (hx : x ∉ Ω) :
    externalAnchors G A home x = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  have hg := (mem_externalAnchors G A home x v).mp hv
  exact hx (hclosed v hg.2.1 x hg.1.symm)

variable (z : V → Bool)
variable (B : Atomization G (selectedSet z) (retainedCross G (selectedSet z) X home)
  (reservationRow G (selectedSet z) X home) (spokeClass X home))

/-- The literal pointwise normal omission bill has EXACTLY P's rowDebt form. -/
theorem normal_debt_original_sample (hSA : selectedSet z ⊆ A) :
    (B.partition.debt (omittedNormal G (selectedSet z) X home B A) : ℝ) ≤
      2 * ∑ x, rowDebt (externalAnchors G A home x) z := by
  have h := normal_debt_pointwise G (selectedSet z) X home B A hSA
  simpa only [selectedCount_eq_count, rowDebt] using h

/-- Actual closed-support indexing, ready for P's `64*p*|Ω|` normal expectation. -/
theorem normal_debt_support (hSA : selectedSet z ⊆ A) (Ω : Finset V)
    (hclosed : ∀ v ∈ A, ∀ w, G.Adj v w → w ∈ Ω) :
    (B.partition.debt (omittedNormal G (selectedSet z) X home B A) : ℝ) ≤
      2 * ∑ x : Ω, rowDebt (externalAnchors G A home x.val) z := by
  have he : (∑ x : Ω, rowDebt (externalAnchors G A home x.val) z) =
      ∑ x : V, rowDebt (externalAnchors G A home x) z := by
    calc
      _ = ∑ x ∈ Ω, rowDebt (externalAnchors G A home x) z := by
        convert Finset.sum_coe_sort Ω (fun x : V => rowDebt (externalAnchors G A home x) z) using 1 <;> congr!
      _ = ∑ x : V, rowDebt (externalAnchors G A home x) z := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro x hx hxΩ
        rw [externalAnchors_empty_outside G A home Ω hclosed hxΩ]
        simp [rowDebt, count]
  rw [he]
  exact normal_debt_original_sample G A X home z B hSA

/-- Cross debt keeps its selected-center indicator; a two-center failed atom
is wholly deferred with weight two and is never charged as two half-atoms. -/
theorem cross_debt_original_sample (hXS : Disjoint X (selectedSet z)) :
    (B.partition.debt (omittedCross G (selectedSet z) X home B.partition) : ℝ) ≤
      2 * ∑ v, bit (z v) * rowDebt (crossRow G X home v) z := by
  have h := cross_debt_pointwise G (selectedSet z) X home B.partition hXS
  have he : (∑ v ∈ selectedSet z, (selectedCount (selectedSet z) (crossRow G X home v) : ℝ) *
      if StarWindowBernoulli.bad (crossRow G X home v).card
        (selectedCount (selectedSet z) (crossRow G X home v)) then 1 else 0) =
      ∑ v, bit (z v) * rowDebt (crossRow G X home v) z := by
    simp_rw [selectedCount_eq_count]
    simp only [selectedSet, Finset.sum_filter, bit, rowDebt, ite_mul, one_mul, zero_mul]
  rwa [he] at h

/-- Exactly the exceptional SOURCE-host index accepted by P's `32*p*|X|*r`
producer, with the actual weight-one original atoms. -/
theorem exceptional_debt_original_sample (hSA : selectedSet z ⊆ A) :
    (B.partition.debt (omittedExceptional G (selectedSet z) X home B.partition A) : ℝ) ≤
      ∑ k : X × H, rowDebt (exceptionalRow G A home k.2 k.1.val) z := by
  have h := exceptional_debt_pointwise G (selectedSet z) X home B.partition A hSA
  simpa only [selectedCount_eq_count, rowDebt] using h

/-- The extra selected-center factor meets P's required center-exclusion test. -/
lemma crossRow_excludes_center (v : V) : v ∉ crossRow G X home v := by simp [crossRow]
end StarWindowSource
