import Submission.Statements

/-! A small vertex routing set for the partial packing lemma. -/
namespace EG
open Finset Filter

def VertexReserveClaim : Prop := ∀ᶠ n : ℕ in atTop, ∀ (A : Vert) (E : Edges),
    A.card ≤ n → (n : ℝ)^(0.94 : ℝ) ≤ A.card → CutDense E A ((n : ℝ)^(-0.06 : ℝ)) →
    ∃ U ⊆ A, (U.card : ℝ) ≤ A.card * (n : ℝ)^(-0.06 : ℝ) ∧
      ∀ (t : ℕ) (u v : Fin t → ℕ), t ≤ A.card →
        (∀ i, u i ∈ A \ U ∧ v i ∈ A \ U ∧ u i ≠ v i) →
        (∀ x, routeOccurrences univ u v x ≤ 2) →
        ∃ p : Fin t → List ℕ,
          (∀ i, RoutePath E A n (u i) (v i) (p i) ∧ 3 ≤ (p i).length ∧
            routeInterior (u i) (v i) (p i) ⊆ U) ∧ Pairwise (fun i j => Disjoint (pathE (p i)) (pathE (p j)))

end EG
