import Submission.Paths

noncomputable section
open scoped Classical
namespace Erdos571

/-- Last-edge reservoir for extending short paths. A `Rich x y` can be joined with
`i` intermediate vertices avoiding any forbidden set of size at most `B`. -/
structure Reservoir {V : Type} (G : SimpleGraph V) (i C B M : ℕ) where
  w : V
  X : Finset V
  Y : Finset V
  Z : Finset V
  Rich : V → V → Prop
  wAdj : ∀ x ∈ X, G.Adj w x
  manyX : 2 * C * (B+1) ≤ X.card
  nonempty : Y.Nonempty
  fromY : ∀ y ∈ Y, M ≤ (Z.filter (G.Adj y)).card
  fromZ : ∀ z ∈ Z, M ≤ (Y.filter (G.Adj z)).card
  richCount : ∀ y ∈ Y, X.card ≤ C * (X.filter (fun x => Rich x y)).card
  join : ∀ x ∈ X, ∀ y ∈ Y, Rich x y → ∀ A : Finset V, A.card ≤ B →
    ∃ f : Fin i → V, Function.Injective f ∧ (∀ k, f k ∉ A ∧ f k ≠ x ∧ f k ≠ y) ∧
      (x :: (List.ofFn f ++ [y])).IsChain G.Adj

def FullRouter {V : Type} {G : SimpleGraph V} {k : ℕ} (R : Router G k) (s : ℕ) : Prop :=
  s ≤ R.X.card ∧ s ≤ R.Y.card ∧ R.links = R.X ×ˢ R.Y
end Erdos571
