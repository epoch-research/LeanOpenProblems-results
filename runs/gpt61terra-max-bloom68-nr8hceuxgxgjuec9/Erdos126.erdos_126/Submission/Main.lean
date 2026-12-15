import Submission.Anchors
import Submission.DescentIteration
import Submission.DescentAnalysis
import Submission.PositiveBound
import Submission.CliqueBridge

/-!
# Polynomial bound for prime factors of pair sums

For a positive finite set whose distinct pair sums have prime support `S`
with at least two primes, its cardinality is at most `34 * S.card ^ 6`.
The proof combines the
prime-power product comparisons, valuation trimming, height descent, and
Vandermonde bound developed in the preceding modules.
-/

namespace Erdos126Support

/-- A large primitive smooth clique would have polynomial logarithmic height. -/
theorem primitive_height_bound (S X : Finset ℕ)
    (hk : 2 ≤ S.card) (hprime : ∀ p ∈ S, p.Prime)
    (hpos : Positive X) (hsmooth : SmoothSums S X) (hprimitive : content X = 1)
    (hlarge : 34 * S.card ^ 6 < X.card) :
    Real.log (2 * (height X : ℝ)) < 7 * (S.card : ℝ) ^ 3 := by
  obtain ⟨C, hCX, _, _, _, hCcard, hCpos, _, _, hdesc⟩ :=
    DescentIteration.height_descent_k_of_card_gt_34 S X hk hprime hpos hprimitive
      hsmooth hlarge
  have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hH : 1 ≤ height X := by
    have hp := DescentIteration.height_pos_of_positive X hpos hXne
    omega
  have hR : 1 ≤ height (Trim.normalize C) := by
    have hp := DescentIteration.height_pos_of_positive (Trim.normalize C) hCpos
      (Trim.normalize_nonempty hCne)
    omega
  have hrel := height_le_relative_pow S X C hpos hprimitive hsmooth hCX hCcard
  rw [← Trim.normalize_height C] at hrel
  exact DescentAnalysis.log_height_lt_seven_mul_cube S.card (height X)
    (height (Trim.normalize C)) hk hH hR hrel hdesc

/-- A positive clique with pair sums supported on `S` has polynomial size. -/
theorem positive_smooth_clique_bound :
    ∀ S X : Finset ℕ, (∀ p ∈ S, p.Prime) → 2 ≤ S.card →
      Positive X → SmoothSums S X → X.card ≤ 34 * S.card ^ 6 :=
  PositiveBound.positive_smooth_clique_bound_of_primitive_height primitive_height_bound

/-- Uniform polynomial bound for the exact off-diagonal score. -/
theorem score_card_bound :
    ∀ A : Finset ℕ, A.card ≤ 34 * (Asymptotic.score A) ^ 6 + 1 ∨ A.card ≤ 3 :=
  CliqueBridge.finite_bridge positive_smooth_clique_bound

/-- The exact asymptotic statement, expressed with the local specification. -/
theorem conjecture :
    ∀ (f : ℕ → ℕ), Asymptotic.IsMaximalAddFactorsCard f →
      Filter.Tendsto (fun n : ℕ => (f n : ℝ) / Real.log n) Filter.atTop Filter.atTop :=
  CliqueBridge.erdos_126_of_positive_smooth_clique_bound positive_smooth_clique_bound

end Erdos126Support
