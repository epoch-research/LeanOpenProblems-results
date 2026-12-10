import Submission.HTRecSparse713
import Submission.HTRecCleanup713

/-! The fixed-Γ cleanup conclusion: violation costs a vanishing fraction of
ordered flags; removing also the locally ordered edges costs only O(n√n),
with an absolute constant. -/
open Filter SimpleGraph Finset HeavyTag713 HTRecCleanup713
open scoped Classical
namespace HTRec713

theorem bad_sparse_book {k M C : ℕ} {K ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ n : ℕ in atTop, ∀ G Γ : SimpleGraph (Fin n), (graph k).Free G → BookFree G M →
      (∀ x, (G.degree x : ℝ) ≤ K*Real.sqrt n) → (∀ x, Γ.degree x ≤ C) →
      ((HT713.removedArcs (RootTest k G Γ)).card : ℝ) ≤ ζ*n*Real.sqrt n :=
  bad_sparse_book_of (sparse k _ _ _ C ζ hζ)

theorem exists_trim (s M : ℕ) (K : ℝ) (C : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ n : ℕ in atTop, ∀ G Γ : SimpleGraph (Fin n), (H s).Free G → BookFree G M →
      (∀ x, (G.degree x : ℝ) ≤ K*Real.sqrt n) → (∀ x, Γ.degree x ≤ C) →
      (failedWeight G Γ : ℝ) ≤ (n:ℝ)^2 → ∃ J ≤ G,
        (∀ ⦃x y⦄, J.Adj x y → HT713.p J Γ x y + HT713.p J Γ y x ≤ 2*s) ∧
        ((G.edgeFinset \ J.edgeFinset).card : ℝ) ≤ (4+ζ)*n*Real.sqrt n :=
  exists_trim_book_of (sparse (Pages s) _ _ _ C ζ hζ)

end HTRec713
