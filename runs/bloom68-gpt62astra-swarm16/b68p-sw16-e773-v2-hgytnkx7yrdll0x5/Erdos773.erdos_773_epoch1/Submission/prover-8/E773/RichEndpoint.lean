import Submission.E773.Terminal
import Submission.E773.PrimeSupply9

/-! # The terminal bridge on prime-rich heights

The log-rich dyads need only occur frequently at `atTop`. Restricting `atTop`
to those dyads gives a nontrivial filter on which the palette bound is eventual.
The analytic nonvanishing estimate remains a hypothesis.
-/

noncomputable section
namespace E773.RichEndpoint
open Filter

/-- Heights tending to infinity through the dyads of `PrimeSupply.frequently_rich_log`. -/
def richFilter : Filter ℕ := atTop ⊓ principal
  {Y : ℕ | (Y : ℝ) ≤ 64 * Real.log (Y : ℝ) * ((palette Y).card : ℝ)}

instance richFilter_neBot : richFilter.NeBot :=
  frequently_iff_neBot.mp PrimeSupply.frequently_rich_log

theorem tendsto_id_atTop : Tendsto id richFilter atTop :=
  tendsto_id'.mpr inf_le_left

theorem eventually_rich : ∀ᶠ Y : ℕ in richFilter,
    (Y : ℝ) ≤ 64 * Real.log (Y : ℝ) * ((palette Y).card : ℝ) :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ hY => hY)

/-- The pointwise hypotheses for using a wave estimate on the terminal maximizer.
The real-part and imaginary-part conditions are stated on the same root box as the mean. -/
theorem optWave_bounds (Y : ℕ) :
    Supported Y (Terminal.optWave Y) ∧ UnitBound (Terminal.optWave Y) ∧
    massSq Y (Terminal.optWave Y) ≤ 2 ∧
    (∀ z ∈ rootBox Y, (Terminal.optWave Y z).im = 0) ∧
    ∀ z ∈ rootBox Y, 0 ≤ (Terminal.optWave Y z).re ∧ (Terminal.optWave Y z).re ≤ 1 :=
  ⟨Terminal.optWave_supported Y, Terminal.optWave_unit Y, Terminal.optWave_mass_le Y,
    fun z _ => (Terminal.optWave_real Y z).1, fun z _ => (Terminal.optWave_real Y z).2⟩

/-- Nonvanishing above one fixed power threshold, just on the extremizing wave
and eventually on the rich heights, contradicts `Terminal.Target`. -/
theorem not_target_of_nonzero {b : ℝ} (hb : 0 < b)
    (h : ∀ᶠ Y : ℕ in richFilter, (Y : ℝ) ^ (-b) ≤ (mean Y (Terminal.optWave Y)).re →
      tradeForm Y (Terminal.optWave Y) (Terminal.optWave Y)
        (Terminal.optWave Y) (Terminal.optWave Y) ≠ 0) : ¬ Terminal.Target :=
  Terminal.not_target_of_threshold tendsto_id_atTop hb h

end E773.RichEndpoint
