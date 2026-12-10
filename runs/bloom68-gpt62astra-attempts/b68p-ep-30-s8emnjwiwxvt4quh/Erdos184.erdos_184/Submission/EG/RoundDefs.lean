import Submission.EG.RouteDefs

/-! # Fractional packet assignment interface -/
namespace EG184
open scoped Classical
/-- `I` packets, options in `A`, each option charges up to two distinct vertices. -/
def RoundProp (I A V : Type*) [Fintype I] [Fintype A] [Fintype V] : Prop :=
  ∀ (w : I → A → ℝ) (hit : I → A → Finset V),
    (∀ i a, 0 ≤ w i a) → (∀ i, ∑ a, w i a = 1) → (∀ i a, (hit i a).card ≤ 2) →
    ∃ f : I → A, (∀ i, 0 < w i (f i)) ∧ ∀ v,
      ((Finset.univ.filter (fun i => v ∈ hit i (f i))).card : ℝ) ≤
        (∑ i, ∑ a, if v ∈ hit i a then w i a else 0) + 5
end EG184
