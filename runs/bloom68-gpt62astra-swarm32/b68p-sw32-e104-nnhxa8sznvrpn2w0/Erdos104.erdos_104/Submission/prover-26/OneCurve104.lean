import Submission.RealLens104

/-! The one-supported, three-primary unit-circle bound in ordinary coordinates. -/

namespace Erdos104.OneCurve

open RealLens

/-- The polynomial is tested on `a` alone. The three witness points must be distinct,
but the pools from which they are drawn need not be disjoint. -/
def Witness {K : Type*} [Field K] (A B C : Finset (Pt K))
    (F : MvPolynomial (Fin 2) K) (q : Pt K) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    Inc a q ∧ Inc b q ∧ Inc c q ∧ MvPolynomial.eval ![a.1, a.2] F = 0

/-- Finite estimate for **distinct centers**. Each primary pool separately has at
most `n` points; there is no size hypothesis on `Q`. -/
def Bound (K : Type*) [Field K] (D k n : ℕ) : Prop :=
  ∀ (A B C Q : Finset (Pt K)), A.card ≤ n → B.card ≤ n → C.card ≤ n →
    ∀ F : MvPolynomial (Fin 2) K, F ≠ 0 → F.totalDegree ≤ D →
      (∀ q ∈ Q, Witness A B C F q) → k * Q.card ≤ n ^ 2

end Erdos104.OneCurve
