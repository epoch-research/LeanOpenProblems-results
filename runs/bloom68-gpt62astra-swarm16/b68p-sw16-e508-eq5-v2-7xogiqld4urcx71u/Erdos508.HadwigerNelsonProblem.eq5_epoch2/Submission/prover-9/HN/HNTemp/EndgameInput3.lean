import Submission.HN.HN3.OpenColor
import Submission.HN.HNTemp.RibbonDomain
import Submission.HN.HNTemp.LocalHue15

/-! # The actual ribbon domain of a regularized binary rim

The open signs agree with the two mask fibers only almost everywhere. We do not
assert pointwise containment of `HNRibbon.oppositeSums U V` in `R16Mask.oppositeSums b`.
Instead use the a.e. transfer and open-set color repair from `HN3.OpenColor`.
-/

namespace HNTemp.EndgameInput3
open Set MeasureTheory

variable [MeasurableSpace Circle] [BorelSpace Circle]
variable {μ : Measure Circle} [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
variable {g : Bool → Circle → ℝ} {c : ℂ → Fin 5} {hue : Bool → Fin 5}
variable {x : ℂ} {b : Circle → Bool} {U V : Set Circle}

/-- From the two open representatives, obtain the **unframed** total coloring
used by the ribbon endgame. `UnitProperOn` quantifies over every unit edge of
this exact open domain, with no exceptional vertex set. -/
theorem exists_ribbon_color (H : R16Mask.BinaryRim μ g c hue x b)
    (hinj : Function.Injective hue) (hc : AEMeasurable c volume)
    (hp : ∀ z w : ℂ, dist z w = 1 → c z ≠ c w)
    (hUo : IsOpen U) (hVo : IsOpen V)
    (hU : {u | b u = false} =ᵐ[μ] U) (hV : {u | b u = true} =ᵐ[μ] V) :
    ∃ d : ℂ → Fin 3, AEMeasurable d volume ∧ HN15.UnitProperOn d (HNRibbon.oppositeSums U V) := by
  obtain ⟨d, hd, hprop⟩ := HN3.exists_proper3_on_open H hinj hc hp hU hV
    (HNRibbon.isOpen_oppositeSums hUo hVo) (by
      rintro z ⟨u, hu, v, hv, _, _, he⟩
      exact ⟨u, hu, v, hv, he.symm⟩)
  exact ⟨d, hd, fun {_ _} hz hw hzw ↦ hprop _ hz _ hw hzw⟩

end HNTemp.EndgameInput3
