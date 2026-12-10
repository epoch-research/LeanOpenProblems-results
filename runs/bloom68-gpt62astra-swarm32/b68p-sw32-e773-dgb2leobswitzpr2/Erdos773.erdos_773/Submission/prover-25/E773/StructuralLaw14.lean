import Submission.E773.Ensemble

/-! # The purely combinatorial product-piece line target -/

namespace E773

/-- An actual full-scale cloud in the third piece of any dense synchronized triple.
The error is on its original carrier, not a layer or difference carrier. -/
def StructuralLaw : Prop := ∃ E : ℕ, ∀ {l K P : ℕ} (X Y Z : Piece (bigN l) K),
  2 ≤ K → K^E ≤ l → bigN l ≤ P → P ≤ K * bigN l →
  syncData l K P X.pts Y.pts Z.pts →
  ∃ Q : ℕ, 0 < Q ∧ Q ≤ K^E ∧ ∃ α b : T, cloud P (bigN l) (K^E) Q α b Z.pts

end E773
