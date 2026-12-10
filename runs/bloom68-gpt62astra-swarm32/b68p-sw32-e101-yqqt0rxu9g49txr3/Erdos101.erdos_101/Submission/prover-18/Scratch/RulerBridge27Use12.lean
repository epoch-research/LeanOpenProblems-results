import Submission.Scratch.RulerBridge12
import Submission.FlexArithmetic27

/-! # Optional handoff to the actual f-357 arithmetic API

There is no arithmetic descent proof here. We supply its missing finite dimension,
finite generation and incidence inputs, then call `FlexLift.basisRows_numberField`.
The projective velocity classification (`SlopeModel`) is still an additional hypothesis.
-/

namespace Erdos101.RulerBridge

open RulerSeed UniversalPivots

variable {K I J T : Type*} [Field K] {H : J → Set I} {μ : I → K} {τ : J → T} {S : Finset I}

/-- The standalone light-weight scalar space is definitionally f-357's actual submodule. -/
theorem flexSpace_eq_flexLift (H : J → Set I) (μ : I → K) :
    flexSpace H μ = FlexLift.flexSpace H μ := rfl

theorem finiteDimensional_flexLift (cover : ∀ i, Reached S (fourParents H μ τ) i) :
    FiniteDimensional K (FlexLift.flexSpace H μ) := finiteDimensional_of_supported cover le_rfl

/-- The pivot labels for *any* supported independent family can be chosen from `S` itself. -/
theorem exists_seed_pivots (cover : ∀ i, Reached S (fourParents H μ τ) i)
    {R : Type*} [Fintype R] [DecidableEq R] (g : Matrix R I K)
    (hg : ∀ r, g r ∈ FlexLift.flexSpace H μ) (hli : LinearIndependent K (fun r => g r)) :
    ∃ p : R → S, (g.submatrix id (Subtype.val ∘ p)).det ≠ 0 := by
  obtain ⟨p,hp⟩ := UniversalPivots.exists_pivots (g.submatrix id (Subtype.val : S → I))
    (independent_on_seed cover hg hli)
  exact ⟨p,hp⟩

variable {edge : J → Fin 4 → I} {m b : I → ℝ} {t y : J → ℝ}

/-- If f-357's velocity model is given, no further field, basis, finiteness, or pivot
hypotheses are needed for the number-field envelope. The row bound uses the *same* seed. -/
theorem numberField_of_reached_of_slopeModel (h : Marked edge m b t y)
    (cover : ∀ i, Reached S (fourParents (rowLabels edge) m t) i)
    (hv : FlexLift.SlopeModel (rowLabels edge) m t) :
    ∃ n ≤ S.card, ∃ g : Module.Basis (Fin n) ℝ (FlexLift.flexSpace (rowLabels edge) m),
      ∃ (C : IntermediateField ℚ ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (s : I → ℝ),
      NumberField C ∧ IsUnit A ∧ (∀ i, s i ≠ 0) ∧ ∀ j i, s i * (A * basisRows g) j i ∈ C := by
  let Y := FlexLift.flexSpace (rowLabels edge) m
  let := finiteDimensional_flexLift cover
  let g := Module.finBasis ℝ Y
  refine ⟨Module.finrank ℝ Y,finrank_le_card_of_supported cover le_rfl,g,?_⟩
  exact FlexLift.basisRows_numberField g (seedField S m b) (seedField_fg S m b)
    (fun i => (mem_seedField h (cover i)).1)
    (fun e i hi => by simpa only [add_comm,mul_comm] using marked_iff_mem.mp h e i hi) hv

end Erdos101.RulerBridge
