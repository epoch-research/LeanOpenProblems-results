import Submission.Proof713.Twins713.Common
import Submission.Proof713.Twins713.QuotientCount

/-!
# Finite full-block quotient and lift

The main interface is `Erdos713.Twins.finite_quotient`. Here `Rep f` consists
of the smaller endpoints of the two-element orbits and `J = quotientGraph G f`.
The actual copy (not just its existence proof) is `quotientCopy G f hf`, with
vertex map `lift f : Rep f × Fin 2 → V`.

`quotient_flags_le` accepts the partner hypothesis in the `f x ≠ x` orientation
of the matching interface. It bounds the loss by `2 * F * D + 3 * n * (D - t)`,
where `F` counts fixed points and all subtractions are in `ℕ`. The additional
within-pair loss sometimes budgeted as `+ n` is already covered by asymmetry.
-/

namespace Erdos713.Twins
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The requested single-constant error estimate, with absolute constant `3`. -/
theorem quotient_flags_le_three_mul_error (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V) (hf : Function.Involutive f) (t D : ℕ)
    (ht : ∀ x, x ≠ f x → t ≤ cg G x (f x)) (hd : ∀ x, G.degree x ≤ D) :
    #(flags G) ≤ 4 * #(flags (quotientGraph G f)) +
      3 * (#(fixedPoints f) * D + Fintype.card V * (D - t) + Fintype.card V) := by
  have h := quotient_flags_le G f hf t D (fun x hx ↦ ht x hx.symm) hd
  omega

/-- **Finite lift for the full-block quotient.** No positivity, nonemptiness,
or fixed-point-free hypothesis is needed. The copy uses the explicit map
`lift f`, and the displayed estimate counts ordered flags. -/
theorem finite_quotient (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V) (hf : Function.Involutive f) (t D : ℕ)
    (ht : ∀ x, x ≠ f x → t ≤ cg G x (f x)) (hd : ∀ x, G.degree x ≤ D) :
    let J := quotientGraph G f
    Nonempty ((J.comap (Prod.fst : Rep f × Fin 2 → Rep f)).Copy G) ∧
    Fintype.card V = 2 * Fintype.card (Rep f) + #(fixedPoints f) ∧
    #(flags G) ≤ 4 * #(flags J) + 2 * (#(fixedPoints f) * D) +
      3 * (Fintype.card V * (D - t)) ∧
    excess J 1 ≤ excess G 2 ∧ J.maxDegree ≤ D :=
  ⟨⟨quotientCopy G f hf⟩, card_eq_twice_card_rep_add_fixed f hf,
    quotient_flags_le G f hf t D (fun x hx ↦ ht x hx.symm) hd,
    quotient_excess_le G f hf, quotient_maxDegree_le G f hf D hd⟩

end
end Erdos713.Twins
