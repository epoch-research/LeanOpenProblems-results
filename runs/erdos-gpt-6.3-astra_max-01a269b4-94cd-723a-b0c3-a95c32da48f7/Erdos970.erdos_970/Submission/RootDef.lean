import Submission.ShellDef

/-! # The first two levels and the full interval -/

set_option autoImplicit false
noncomputable section
namespace E970
open Real Finset Filter

/-- Permanent starting cutoff of the sieve. -/
def rootCut (X : ℝ) := ⌊√X⌋₊

/-- Uniform in the removed residue, with an arbitrarily large leading constant. -/
def Survivor : Prop := ∀ J : ℝ, 1 ≤ J → ∀ᶠ X : ℝ in atTop, ∀ a : ℤ,
  J * X * log (log X) / (log X)^2 ≤ col X a 1 (rootCut X)

namespace Tree

/-- At the root of each common subtree. -/
def Face : Prop := ∀ K J : ℝ, 10 ≤ K → 1 ≤ J → ∀ᶠ X : ℝ in atTop,
  ∀ (a : ℤ) (G : Fund), Bank X a K G →
  ∀ R S : ℝ, 0 < R → 0 < S → 0.35*log X ≤ log R → log R ≤ 0.36*log X →
    0.16*log X ≤ log S → log S ≤ 0.17*log X →
    (J * X * log (log X) / (log X)^2) * (block R).card / R * (block S).card / S ≤
      ∑ r ∈ block R, ∑ s ∈ block S, G true (r*s) s

def first (X : ℝ) := pr (exp (0.35 * log X)) (exp (0.37 * log X))
def second (X : ℝ) := pr (exp (0.16 * log X)) (exp (0.18 * log X))

/-- At depth two after summing over first prime blocks. -/
def Cross : Prop := ∀ K J : ℝ, 10 ≤ K → 1 ≤ J → ∀ᶠ X : ℝ in atTop,
  ∀ (a : ℤ) (G : Fund), Bank X a K G →
    J * X * log (log X) / (log X)^2 ≤
      ∑ r ∈ first X, ∑ s ∈ second X, G true (r*s) s

/-- Both initial transitions are live and contribute to the original fund. -/
def Return : Prop := ∀ K : ℝ, 10 ≤ K → ∀ᶠ X : ℝ in atTop,
  Live true (log X) (rootCut X) ∧
  ∀ (a : ℤ) (G : Fund), Bank X a K G →
    ∑ r ∈ first X, ∑ s ∈ second X, G true (r*s) s ≤ G true 1 (rootCut X)

end Tree
end E970
