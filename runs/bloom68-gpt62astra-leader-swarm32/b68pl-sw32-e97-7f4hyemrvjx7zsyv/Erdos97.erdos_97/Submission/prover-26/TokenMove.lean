import Submission.TokenProduct
import Submission.TokenLabels

/-! Adapters from six-stage token labels to generic prefix products. -/

open scoped BigOperators
namespace TokenLabels

lemma eval_move {M : Type*} [CommMonoid M] (g : Token → Color → M)
    (hg : ∀ j, ∏ l, g j l = 1) (x : Label) (k : Fin 4) :
    TokenProduct.eval (assign (move x k)) g =
      TokenProduct.eval (assign x) g * g (moveToken x k) (act x) := by
  apply prod_move (fun j c ↦ ∏ l ∈ Finset.Iio c, g j l)
  exact TokenProduct.prefix_next (g (moveToken x k)) (hg _) (act x)

lemma eval_base_counts {M : Type*} [CommMonoid M] (b : Color → M) (x : Label) :
    TokenProduct.eval (assign x) (fun _ ↦ b) =
      (∏ w : Color, (∏ l ∈ Finset.Iio w, b l) ^ 3) * (∏ l ∈ Finset.Iio (act x), b l) :=
  TokenProduct.eval_base_active (assign x) b (act x) 3 (card_fiber x)
end TokenLabels
