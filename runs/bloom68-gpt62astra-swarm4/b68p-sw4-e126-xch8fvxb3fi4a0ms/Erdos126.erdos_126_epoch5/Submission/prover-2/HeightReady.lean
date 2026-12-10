import Submission.Height
import Submission.Anchor

/-! # The local height bound from the anchor inequality -/

namespace Erdos126

/-- At most `S.card` members of `A` lie below the given logarithmic height threshold around `a`. -/
theorem few_near (A S : Finset ℕ) (H a : ℕ)
    (hpos : ∀ x ∈ A, 0 < x)
    (hsm : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x + y).primeFactors ⊆ S)
    (hgcd : A.gcd id = 1) (hH : H ∈ A) (ha : a ∈ A) :
    (A.filter (fun b => (4 * (S.card : ℝ) + 4)^3 *
      Real.log ((max a b / a.gcd b : ℕ) : ℝ) < Real.log H)).card ≤ S.card :=
  few_near_of_anchor A S H a hpos hsm hgcd hH ha
    (fun T L hs hr hL b hb => anchor_le A S T L hpos hs hr hL hsm b hb)

end Erdos126
