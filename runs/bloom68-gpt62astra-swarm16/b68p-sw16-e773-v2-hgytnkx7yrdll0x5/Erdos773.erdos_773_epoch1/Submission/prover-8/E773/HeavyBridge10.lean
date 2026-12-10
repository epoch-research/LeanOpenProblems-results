import Submission.E773.AnalyticEndpoint
import Submission.E773.ClipTransfer10
import Submission.E773.SlotSym

/-! # From one tested slot to the matched two-heavy estimate

`FirstSlotPower` is the remaining one-heavy analytic input. Slot symmetries move
its tested wave without changing it; clipping is applied only to the other heavy
wave. Both steps keep the input flatness power `b`.
-/
namespace E773.HeavyBridge10
open Filter
open RichEndpoint (richFilter)

/-- At height `Y`, only the first wave is tested for flatness and allowed to be unbounded. -/
def FirstSlot (Y : ℕ) (τ E : ℝ) : Prop :=
  ∀ h g u v : Wave, Supported Y h → Supported Y g → Supported Y u → Supported Y v →
    massSq Y h ≤ 1 → UnitBound g → UnitBound u → UnitBound v → Flat Y h τ →
    ‖tradeForm Y h g u v‖ ≤ E

/-- The gain and constant may depend on `b`, but are uniform in the height and all four waves. -/
def FirstSlotPower : Prop :=
  ∀ b > (0 : ℝ), ∃ e > (0 : ℝ), ∃ C ≥ (0 : ℝ),
    ∀ᶠ Y : ℕ in richFilter, FirstSlot Y ((Y : ℝ) ^ (-b)) (C * (Y : ℝ) ^ (-e))

/-- All four choices of tested slot have exactly the first-slot bound. -/
theorem oneHeavy_of_firstSlot {Y : ℕ} {τ E : ℝ} (h : FirstSlot Y τ E) :
    Clip10.OneHeavy Y τ E := by
  intro w i hs hm hu hf
  have bound (g u v : Fin 4) (hg : g ≠ i) (hu' : u ≠ i) (hv : v ≠ i) :
      ‖tradeForm Y (w i) (w g) (w u) (w v)‖ ≤ E :=
    h _ _ _ _ (hs i) (hs g) (hs u) (hs v) hm (hu g hg) (hu u hu') (hu v hv) hf
  change ‖tradeForm Y (w 0) (w 1) (w 2) (w 3)‖ ≤ E
  fin_cases i
  · apply bound 1 2 3 <;> decide
  · rw [SlotSym.flip]; apply bound 0 3 2 <;> decide
  · rw [SlotSym.swap]; apply bound 3 0 1 <;> decide
  · rw [SlotSym.reverse]; apply bound 2 1 0 <;> decide

/-- Clipping at unit mass gives `(e/4, C+2)`; passing to the matched mass bound `2`
doubles the flatness threshold and multiplies the error by `16`. -/
theorem twoHeavy_of_firstSlot {b e C : ℝ} (he : 0 < e) (hC : 0 ≤ C)
    (h : ∀ᶠ Y : ℕ in richFilter, FirstSlot Y ((Y : ℝ) ^ (-b)) (C * (Y : ℝ) ^ (-e))) :
    ∀ᶠ Y : ℕ in richFilter, Matched.TwoHeavy Y (2 * (Y : ℝ) ^ (-b))
      ((16 * (C + 2)) * (Y : ℝ) ^ (-(e / 4))) := by
  have hTwo := Clip10.one_to_two (tendsto_id'.mp RichEndpoint.tendsto_id_atTop)
    RichEndpoint.eventually_rich (fun Y : ℕ => (Y : ℝ) ^ (-b)) he hC
    (h.mono fun _ hY => oneHeavy_of_firstSlot hY)
  filter_upwards [hTwo] with Y hY
  simpa only [mul_assoc] using Matched.twoHeavy_of_unitMass hY

/-- The exact heavy-input hypothesis of `Matched.not_target_of_estimates`. -/
theorem heavyPower_of_firstSlot (h : FirstSlotPower) : Matched.HeavyPower := by
  intro b hb
  obtain ⟨e, he, C, hC, hY⟩ := h b hb
  exact ⟨e / 4, by positivity, 16 * (C + 2), by positivity, twoHeavy_of_firstSlot he hC hY⟩

end E773.HeavyBridge10
