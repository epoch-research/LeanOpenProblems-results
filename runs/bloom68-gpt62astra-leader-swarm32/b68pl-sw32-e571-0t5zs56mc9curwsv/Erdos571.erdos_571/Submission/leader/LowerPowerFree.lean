import Submission.LowerFiniteTemplate
import Submission.LowerIndependentSelection
import Submission.LowerRooted
/-! A generic polynomial function graph cannot contain an uncountable rooted power. -/
open Fintype SimpleGraph
namespace Erdos571.Lower
theorem power_free_polyFunc_of_uncountable {F K R I B Z W J : Type*}
    [Field F] [Field K] [Algebra F K] [Countable F] [Uncountable J]
    [Fintype R] [Fintype I] [Fintype B] [Fintype Z] [Fintype W]
    (T : SimpleGraph (R ⊕ I)) [Fintype T.edgeSet]
    (hR : ∀ r r', ¬ T.Adj (.inl r) (.inl r')) (hn : Nonempty I)
    (hadim : card I = card W) (hbdim : card T.edgeSet = card B) (eqv : (Z ⊕ W) ≃ B)
    (c : W × Mon (Fin (card B * card R + 1) × T.edgeSet) (B ⊕ Z) → K)
    (hind : AlgebraicIndependent F c) :
    (Rooted.power T J).Free (funcGraph (polyFunc c)) := by
  classical
  rintro ⟨h⟩
  let i₀ : I := Classical.choice hn
  let u (j : J) := hostAug eqv (h (.inr (j,i₀)))
  have hu : Function.Injective u := by
    intro x y hxy
    exact congrArg Prod.fst (Sum.inr.inj (h.injective (hostAug_injective eqv hxy)))
  let s := card B * card R + 1
  obtain ⟨f, coord, hf⟩ := select_independent_coordinates_with c hind u hu s
  let h' := h.comp (Rooted.powerMapCopy T f)
  let vS (k : Fin s) : R ⊕ (Fin s × I) := .inr (k,i₀)
  have hinds : AlgebraicIndependent F (Sum.elim c (fun k => hostAug eqv (h' (vS k)) (coord k))) := hf
  have hle := card_le_of_polyFunc_copy eqv c h' (Rooted.powerEdges T (Fin s) hR) vS coord hinds
  simp only [card_fin, card_prod, card_sum, hadim, hbdim] at hle
  dsimp only [s] at hle
  nlinarith only [hle]
end Erdos571.Lower
