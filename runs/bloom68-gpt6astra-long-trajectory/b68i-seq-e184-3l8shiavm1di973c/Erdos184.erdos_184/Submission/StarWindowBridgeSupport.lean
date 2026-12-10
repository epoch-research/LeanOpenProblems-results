import Submission.StarWindowFiniteKernelProbability

/-!
# Finite positive support without success conditioning

Dropping zero-weight atoms loses no mass and changes no expectation. This lets
the physical path map consume support proofs, while retaining the original
unconditioned bridge law and its proved marginal bounds.
-/

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowBridge
open FiniteLaw StarWindowFiniteKernel
variable {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]

abbrev PositiveSupport (L : Distribution Ω) := {w : Ω // 0 < L.weight w}

lemma sum_positive_support (L : Distribution Ω) (f : Ω → ℝ) :
    (∑ w : PositiveSupport L, L.weight w * f w) = ∑ w, L.weight w * f w := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun w => 0 < L.weight w)) (by simp)
    (fun w => L.weight w * f w)]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : 0 < L.weight w
  · simp [hw]
  · have hz : L.weight w = 0 := le_antisymm (le_of_not_gt hw) (L.nonneg w)
    simp [hw, hz]

/-- Remove only zero-weight atoms; this is not conditioning on successful routing. -/
def supportLaw (L : Distribution Ω) : Distribution (PositiveSupport L) where
  weight w := L.weight w
  nonneg w := L.nonneg w
  total := by
    simpa only [mul_one] using (sum_positive_support L (fun _ => 1)).trans (by simpa using L.total)

lemma supportLaw_expectation (L : Distribution Ω) (f : Ω → ℝ) :
    (supportLaw L).expectation (fun w => f w) = L.expectation f :=
  sum_positive_support L f

lemma supportLaw_prob (L : Distribution Ω) (P : Ω → Prop) :
    (supportLaw L).prob (fun w => P w) = L.prob P := by
  simp only [Distribution.prob_eq_expectation]
  exact supportLaw_expectation L (fun x => if P x then 1 else 0)

lemma supportLaw_prob_le (L : Distribution Ω) (P : PositiveSupport L → Prop) (Q : Ω → Prop)
    (h : ∀ w, P w → Q w) : (supportLaw L).prob P ≤ L.prob Q := by
  rw [← supportLaw_prob L Q]
  exact prob_mono _ h

lemma prob_map (L : Distribution Ω) (f : Ω → Ξ) (P : Ξ → Prop) :
    (L.map f).prob P = L.prob (fun w => P (f w)) := by
  simp only [Distribution.prob_eq_expectation, Distribution.expectation_map]

lemma mapped_support_prob_le (L : Distribution Ω) (f : PositiveSupport L → Ξ)
    (P : Ξ → Prop) (Q : Ω → Prop) (h : ∀ w, P (f w) → Q w) :
    ((supportLaw L).map f).prob P ≤ L.prob Q := by
  rw [prob_map]
  exact supportLaw_prob_le L _ Q h

end StarWindowBridge
