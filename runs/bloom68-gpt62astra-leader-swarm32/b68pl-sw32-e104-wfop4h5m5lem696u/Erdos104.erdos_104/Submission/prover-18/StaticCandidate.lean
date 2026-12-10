import Submission.RawCubeBranch

/-! # Positive-density three-alternative finite row contract -/
noncomputable section
open Filter
namespace Erdos104.StaticCatalog
open RawCubeBranch
variable {k L : Type*} [Field k] [Field L] [Algebra k L]
variable {E B C : ℕ → Type*}

abbrev sectionAt {X : ℕ → Type*} {T : Type*} (f : Sigma X → T) (n : ℕ) (i : X n) : T := f ⟨n,i⟩

/-- A finite observed row. The width is *not* identified with `n`, the row index. -/
abbrev Tests (A : Sigma E → k) (b : ∀ n, E n → B n) (c : ∀ n, E n → C n)
    (x : Sigma B → L) (y : Sigma C → L) (q : Sigma E → L) (σ₀ : k ≃+* k) (σ : L ≃+* L)
    (D n : ℕ) (T : Finset (E n)) : Prop :=
  Nonempty (SingleTests T (sectionAt A n) (b n) (sectionAt x n) σ₀ σ D) ∨
  Nonempty (SingleTests T (sectionAt A n) (c n) (sectionAt y n) σ₀ σ D) ∨
  Nonempty (PairData T (sectionAt A n) (b n) (c n) (sectionAt x n) (sectionAt y n) (sectionAt q n) σ₀ σ D)

/-- Catalog carriers survive on a uniformly positive density of the original marks in
arbitrarily large rows; width and both complexity budgets are external to each retained set. -/
def Candidate (w : ℕ → ℕ) (A : Sigma E → k) (b : ∀ n, E n → B n) (c : ∀ n, E n → C n)
    (x : Sigma B → L) (y : Sigma C → L) (q : Sigma E → L) (σ₀ : k ≃+* k) (σ : L ≃+* L) : Prop :=
  ∃ D, 2 ≤ D ∧ ∃ J, 0 < J ∧ ∃ᶠ n in atTop, ∃ T : Finset (E n), w n ^ 2 ≤ J * T.card ∧
    Tests A b c x y q σ₀ σ D n T

end Erdos104.StaticCatalog
