import Submission.Proof.Work.SplitRoot32
import Submission.Proof.RealSupport29

/-! # Split-positive secondary nonflat row rule

Only the queried red labels on the original selected set are saturated. The sites, tests,
regular block and upper bound on its free rank refer to one and the same existing native
blue window, including on recursive walls. No assumption on the red window is needed. -/

namespace Erdos1083.RankFiveRule1
open PolarClaims5 PolarForest32 SplitRoot32 MvPolynomial Strat
open scoped Classical

abbrev width (d : ℕ) := SplitEndpoint32.width d 0
abbrev height (d e : ℕ) := (d-e)+d

/-- Before all graded charts, incl. the threshold. Excludes `e=0` through the external
caller `regular_rows`. The block may have coefficients in a different ring from the sites. -/
def Rule (D d e : ℕ) (ε C : ℝ) : Prop := ∀ (L : ℕ) (i : SplitInput RealCanon d e 0 L)
    (X Y : Finset (Space i.A.V)) (T : Charts i X Y 1 0)
    (E : Finset (Space i.A.V × Space i.A.V)) (s : Set (Fin (width d) → ℝ))
    {K : Type} [CommRing K] (b : Block (Fin (width d)) K) (ν : K →+* ℝ),
    b.guardedComplexity ≤ D → s ⊆ (b.mapCoeff ν).regLocus → width d - b.k ≤ height d e - 1 →
    E ⊆ (splitFamily RealCanon d e 0 L).flags i → E ⊆ X ×ˢ Y → s ⊆ T.blueRoot →
    (∀ p ∈ E, T.by' p.2 ∈ s) →
    (∀ p ∈ E, Block.ProjGE (s ∩ {z | eval z (T.blueEq p.1) = 0}) (height d e-2)) →
    (E.card:ℝ) ≤ C * price (d-e) d i.R ε

end Erdos1083.RankFiveRule1
