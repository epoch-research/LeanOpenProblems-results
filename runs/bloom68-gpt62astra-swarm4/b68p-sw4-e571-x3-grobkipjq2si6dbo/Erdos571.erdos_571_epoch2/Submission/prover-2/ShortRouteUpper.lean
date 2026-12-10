import Submission.FiniteRoute
import Submission.ShortPoleScale
import Submission.Regularization

/-! # The short-pole upper-bound transfer

If every realization of a length-`L` two-pole route on `H` contains `F`,
then an extremal upper bound of exponent `1+β` for `H` gives one of exponent
`1+1/(L+1-β)` for `F`. The path-counting input is `PathCount.finiteRoute`;
the degree threshold is passed to the arbitrary-host bound by regularization.
-/

namespace Erdos571
open Filter SimpleGraph

/-- General finite-pattern form, with the old pattern's two shores specified
by `side`. The role of preconnectedness is to orient an ordinary copy in the
clean link up to one common interchange of its two shores. -/
theorem shortRouteUpper {U : Type*} [Fintype U] (H : SimpleGraph U) (side : U → Bool)
    (hpre : H.Preconnected) (hs : ∀ ⦃u v⦄, H.Adj u v → side u ≠ side v)
    (L : ℕ) (hL : 0 < L) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hold : Asymptotics.IsBigO atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (1 + β))) {W : Type*} (F : SimpleGraph W)
    (force : ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      Nonempty (RLRoute H side L G) → F ⊑ G) :
    Asymptotics.IsBigO atTop (fun n : ℕ => (extremalNumber n F : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (1 + 1 / ((L : ℝ) + 1 - β))) := by
  apply Regularization.extremal_isBigO_of_almostRegular (ShortPoleScale.sigma_pos L hβ₁) F
  intro K hK
  obtain ⟨C, hC, h⟩ := ShortPoleScale.regular_of_nat_mass
    (e := fun m => extremalNumber m H) (P := fun {V : Type} (G : SimpleGraph V) =>
      Nonempty (RLRoute H side L G)) hβ₀ hβ₁ hold
    (PathCount.finiteRoute H side hpre hs L hL) K hK
  exact ⟨C, hC, fun G _ d hd hv => force G (h G d hd hv)⟩

end Erdos571
