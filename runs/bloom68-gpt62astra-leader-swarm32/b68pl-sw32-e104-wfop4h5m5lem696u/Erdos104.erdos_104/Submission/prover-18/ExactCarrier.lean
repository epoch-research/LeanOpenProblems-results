import Mathlib

/-! # Interface between external five-record rectangles and the product-field rigidity law -/
namespace Erdos104.ExactCarrier
open Filter
universe u

def quad {L : Type*} [Field L] (c : Fin 4 → L) (z w : L) :=
  c 0*z*w + c 1*z + c 2*w + c 3

def equation {L : Type*} [Field L] (a b : Fin 5 → L) : Prop :=
  let d := fun i ↦ a i-b i
  (d 2*d 1+d 0*d 3)^2 = d 0*d 1*(d 0*d 1-4)*(d 4)^2

/-- The external common-carrier law, in exactly the arity needed for dense row marks. -/
class HasLaw (L : Type u) [Field L] : Prop where
  common {E I J : Type u} (V : Ultrafilter E) (u : E → I) (v : E → J)
    (a : Fin 5 → I → L) (b : Fin 5 → J → L)
    (ha : ∀ j ∈ ({0,1} : Finset (Fin 5)), Tendsto (a j ∘ u) (V : Filter E) cofinite)
    (hb : ∀ j ∈ ({0,1} : Finset (Fin 5)), Tendsto (b j ∘ v) (V : Filter E) cofinite)
    (he : ∀ i j, equation (a · i) (b · j))
    (hn : ∃ᶠ e in (V : Filter E), a 4 (u e) ≠ b 4 (v e)) :
    ∃ c : Fin 4 → L, c ≠ 0 ∧ ∀ᶠ e in (V : Filter E),
      quad c (a 0 (u e)) (a 1 (u e)) = 0 ∧ quad c (b 0 (v e)) (b 1 (v e)) = 0

end Erdos104.ExactCarrier
