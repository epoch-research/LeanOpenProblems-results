import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionDepLatinRepairCoreMain
import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionDepLatinRepairCoreRetention

/-!
# Numerical constants from the normalized partial-Latin argument

Only the scalar estimates are formalized here. Producing the row-permutation
input from a partial Latin square is not assumed to have been formalized.
-/
noncomputable section
namespace LatinRepairCore

/-- Radius used in the audited robust theorem. -/
def latinRadius (eps delta : ℝ) : ℝ := 7 * Real.sqrt (eps + delta)

/-- Associativity estimate after normalization. -/
def latinEta (eps delta : ℝ) : ℝ :=
  3 * delta + 14 * eps + (6 * delta + 32 * eps) / (1 - delta - 5 * eps)

/-- The parameter verification, also valid at zero error. -/
theorem latin_parameter_bounds {eps delta : ℝ} (heps : 0 ≤ eps) (hdelta : 0 ≤ delta)
    (hsmall : eps + delta ≤ 1 / 490000) :
    0 ≤ latinRadius eps delta ∧ latinRadius eps delta ≤ 1 / 100 ∧
    latinEta eps delta + eps ≤ (latinRadius eps delta) ^ 2 ∧
    delta + 5 * eps ≤ (latinRadius eps delta) ^ 2 ∧
    delta + 5 * eps ≤ latinRadius eps delta := by
  have hmu : 0 ≤ eps + delta := add_nonneg heps hdelta
  have hsqrt := Real.sq_sqrt hmu
  have ha0 : 0 ≤ latinRadius eps delta := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hasq : (latinRadius eps delta) ^ 2 = 49 * (eps + delta) := by
    dsimp [latinRadius]
    nlinarith
  have ha : latinRadius eps delta ≤ 1 / 100 := by nlinarith
  have hd : (19 : ℝ) / 20 ≤ 1 - delta - 5 * eps := by linarith
  have hdpos : 0 < 1 - delta - 5 * eps := by linarith
  have hn : 6 * delta + 32 * eps ≤ 32 * (eps + delta) := by linarith
  have hr : (6 * delta + 32 * eps) / (1 - delta - 5 * eps) ≤
      (640 : ℝ) / 19 * (eps + delta) := by
    apply (div_le_iff₀ hdpos).2
    have hprod := mul_le_mul_of_nonneg_left hd
      (show 0 ≤ (640 : ℝ) / 19 * (eps + delta) by positivity)
    nlinarith
  have heta : latinEta eps delta + eps ≤ (latinRadius eps delta) ^ 2 := by
    unfold latinEta
    nlinarith
  have ht : delta + 5 * eps ≤ (latinRadius eps delta) ^ 2 := by nlinarith
  refine ⟨ha0, ha, heta, ht, ?_⟩
  have hsqle : (latinRadius eps delta) ^ 2 ≤ latinRadius eps delta := by
    nlinarith [mul_nonneg ha0 (show 0 ≤ 1 - latinRadius eps delta by linarith)]
  exact ht.trans hsqle

lemma retained_fraction_bound {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 100) :
    1 - 4 * a ≤ 1 - 3 * a - 4 * a ^ 2 := by
  nlinarith [mul_nonneg ha0 (show 0 ≤ 1 - 4 * a by linarith)]

lemma added_labels_bound {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 100) :
    1 / (1 - 10 * a) - (1 - a) ≤ 13 * a := by
  have hd : 0 < 1 - 10 * a := by linarith
  have h : 1 / (1 - 10 * a) ≤ 1 - a + 13 * a := by
    apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg ha0 (show 0 ≤ 2 - 120 * a by linarith)]
  linarith

end LatinRepairCore
