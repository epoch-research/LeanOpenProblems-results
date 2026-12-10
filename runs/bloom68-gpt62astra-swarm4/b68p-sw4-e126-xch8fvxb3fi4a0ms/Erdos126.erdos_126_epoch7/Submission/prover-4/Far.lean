import Submission.Clusters
import Submission.Pair
import Submission.Gram

/-! # Prime-factor bound for partners far from an anchor -/

namespace Erdos126

open Classical in
theorem far_bound (A S : Finset ℕ) (T x : ℕ) (hx : x ∈ A)
    (hpos : ∀ a ∈ A, 0 < a) (hS : ∀ p ∈ S, p.Prime)
    (hsmooth : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S)
    (hcap : ∀ a ∈ A, ∀ b ∈ A, normSum a b ≤ T) (hT : 1 < T) :
    (A.filter fun b => b ≠ x ∧ Real.log (T:ℝ)/2 ≤ Real.log (normSum x b:ℝ)).card ≤
      S.card * (1 + 6 * S.card^2) := by
  apply far_bound_aux A S T x hx hpos hS hT
  · intro a ha b hb hn
    exact pair_balance S (hpos a ha) (hpos b hb) hn (hcap a ha b hb) hS (hsmooth a ha b hb hn)
  · intro a ha b hb hn
    exact pair_lower S (hpos a ha) (hpos b hb) hn (hcap a ha b hb) hS (hsmooth a ha b hb hn)
  · intro p hp B
    exact psd_bound p T B (hS p hp) (by omega)

end Erdos126
