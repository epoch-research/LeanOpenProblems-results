import Submission.Scratch28.AngleBridge
import Submission.Palette18

/-! A counterexample to the Spec bound feeds a single `Palette18.Family` with actual
coefficient-pair rosters, positive density and the affine dual cap on all subrosters. -/

namespace E101PaletteBridge

open E101SpecBridge E101SlopeChart E101Reframe E101AngleBridge
open E101FrontData Erdos101.Palette18 Asymptotics Filter

/-- The four closed cells of the common grid are a palette in the physical slope chart. -/
noncomputable def palette {k : ℝ} {q : Fin 4 → Fin (gridSize k + 1)} {D : OrderedDual}
    (hk : 0 < k) (h : QuantizedBands k q D) : Palette where
  B i := Set.Icc (bandLo k (q i)) (bandHi k (q i))
  M := 1
  Δ := aperture k / 2
  M_nonneg := zero_le_one
  Δ_pos := half_pos (aperture_pos hk)
  compact _ := isCompact_Icc
  bound i x hx := abs_le.mpr ⟨(h.compact i).1.trans hx.1,
    (hx.2.trans (h.compact i).2).trans zero_le_one⟩
  gap i j hij x hx y hy := by linarith only [hx.2, h.gap i j hij, hy.1]

/-- The hypotheses for the finite physical extraction, with no angular or near-axis inputs. -/
theorem of_negation
    (hneg : ¬ (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2)) :
    ∃ P : Palette, ∃ ρ > (0 : ℝ), Nonempty (Family P ρ) := by
  obtain ⟨k, hk, q, ρ, hρ, D, hD⟩ := E101Normalize.from_spec_negation hneg
  exact ⟨palette hk (hD 0).2.2, ρ, hρ, ⟨{
    S := fun j => (D (j+1)).S
    T := fun j => (D (j+1)).P
    role := fun _ => slotName k q
    grow := fun j => (hD (j+1)).1
    assigned := fun j _ hl => slotName_mem (hD (j+1)).2.2 hl
    four := fun j => slotName_four hk (hD (j+1)).2.2
    cap := fun j => (D (j+1)).cap
    dual := fun j => affineDualCap _
    dens := fun j => (hD (j+1)).2.1 }⟩⟩

end E101PaletteBridge
