import Submission.Basic

/-! Quantitative specification for a step that retires vertices in a dense pocket. -/
namespace EG

def DensePeeling : Prop := ∀ {E : ES} {S X T : VS} {q : ℕ}, On E S →
  X ⊆ T → T ⊆ S → T.card ≤ 3 * X.card → (∀ x ∈ X, nb E S x ⊆ T) →
  2^120 ≤ q → q^100 ≤ X.card → X.card ≤ q^101 →
  X.card ≤ 2 * (X.filter (fun x => q^98 ≤ (nb E S x).card)).card →
  ∃ A ⊆ X, X.card ≤ 80 * A.card ∧ ∃ H ⊆ E, Cov H (20 * X.card) ∧ On (E \ H) (S \ A)

end EG
