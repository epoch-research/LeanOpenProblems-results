import Submission.AtlasSlowPins
import Submission.FF.FFWeakSMT

/-!
# Fixed pins on a one-variable function field

The atlas constructed by `FFWeakSMT.atlas` has height `FFHeight.height k` by
construction. Choosing a nonzero derivation once, before the moving point,
therefore gives the atlas slow-pins alternative for the intrinsic pole height.
-/

namespace Erdos104.SlowPins

variable {k K : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K]

/-- For 2304 fixed pins with distinct abscissas, square discriminants force a
uniform bound on the dominant height or a cline equation through three distinct pins. -/
theorem ff_height_or_cline (hK : TauCeti.IsFunctionField k K)
    (pins : Fin 2304 → K × K) (hinj : Function.Injective (Prod.fst ∘ pins)) :
    ∃ B : ℕ, ∀ s r : K, FFHeight.height k r ≤ FFHeight.height k s →
      (∀ i, let D := (s - (pins i).1) * (r - (pins i).2); IsSquare (D * (D - 4))) →
      FFHeight.height k s ≤ B ∨ ∃ i j l : Fin 2304, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
        (cline (pins i) (pins j) (pins l)).eval s r = 0 := by
  obtain ⟨δ, hδ⟩ := FFGlobalDeriv.exists_nonzero_derivation hK
  exact atlas_height_or_cline (FFWeakSMT.atlas hK δ hδ) pins hinj

/-- The same alternative when the moving point and each pin have a common
unit-bar center in `K`. The bound is independent of the point and the centers. -/
theorem ff_unit_bars_height_or_cline (hK : TauCeti.IsFunctionField k K)
    (pins : Fin 2304 → K × K) (hinj : Function.Injective (Prod.fst ∘ pins)) :
    ∃ B : ℕ, ∀ s r : K, FFHeight.height k r ≤ FFHeight.height k s →
      (∀ i, ∃ z w : K, ((pins i).1 - z) * ((pins i).2 - w) = 1 ∧ (s - z) * (r - w) = 1) →
      FFHeight.height k s ≤ B ∨ ∃ i j l : Fin 2304, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
        (cline (pins i) (pins j) (pins l)).eval s r = 0 := by
  obtain ⟨δ, hδ⟩ := FFGlobalDeriv.exists_nonzero_derivation hK
  exact atlas_unit_bars_height_or_cline (FFWeakSMT.atlas hK δ hδ) pins hinj

end Erdos104.SlowPins
