import Submission.E101.Linear.BundleTransport

/-! # Compact frozen seeds

For directional fits one can feed the actual rebase to `Stationary.Scenery`
on the unit coefficient sphere. Normalization changes **all** evaluations
by the same positive factor; it is not done separately at the four flags.
The underlying `ProfileFrame` still gives exact (unnormalized) transport.
-/
namespace E101.Bundle
open Process Stationary NormedSpace Metric
noncomputable section

abbrev Directions (r : ℕ) := ↥(sphere (0 : Vec r) 1)

theorem directions_nonempty {r : ℕ} (hr : 0 < r) : Nonempty (Directions r) := by
  let j : Fin r := ⟨0,hr⟩
  refine ⟨⟨normalize (unitVec j),mem_sphere_zero_iff_norm.mpr (norm_normalize ?_)⟩⟩
  intro h; simpa [unitVec] using congrFun h j

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {r : ℕ} (F : ProfileFrame Ω r)

private theorem image_ne (g : Cell) (z : Ω) (c : Directions r) : F.T g z c.val ≠ 0 :=
  (F.T g z).map_ne_zero_iff.mpr (ne_zero_of_mem_unit_sphere c)

/-- Continuous on the compact sphere in each fiber. -/
def ProfileFrame.directionMap (g : Cell) (z : Ω) : C(Directions r, Directions r) where
  toFun c := ⟨normalize (F.T g z c.val), mem_sphere_zero_iff_norm.mpr (norm_normalize (image_ne F g z c))⟩
  continuous_toFun := by
    have hc := (F.T g z).toLinearMap.continuous_of_finiteDimensional.comp (continuous_subtype_val (p := (· ∈ sphere (0 : Vec r) 1)))
    exact ((hc.norm.inv₀ fun c => norm_ne_zero_iff.mpr (image_ne F g z c)).smul hc).subtype_mk _

@[simp] theorem ProfileFrame.directionMap_val (g : Cell) (z : Ω) (c : Directions r) :
    (F.directionMap g z c).val = normalize (F.T g z c.val) := rfl

/-- A compact, metrizable scenery mark, with strict transport at every root. -/
def ProfileFrame.directionCocycle : Scenery.Cocycle Ω (Directions r) where
  transport := F.directionMap
  meas g c := by
    have hm := measurable_pi_lambda _ (F.measurable_T g c.val)
    exact (hm.norm.inv.smul hm).subtype_mk
  zero z c := Subtype.ext (by rw [F.directionMap_val,F.zero,normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere c)])
  add g h z c := Subtype.ext <| by
    simp only [F.directionMap_val,F.add]
    change _ = normalize (F.T g (h +ᵥ z) (‖F.T h z c.val‖⁻¹ • F.T h z c.val))
    rw [map_smul,normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr (image_ne F h z c)))]

/-- Recover the exact transported readout from a normalized seed and its scale. -/
theorem ProfileFrame.rescale_direction (g : Cell) (z : Ω) (c : Directions r) :
    ‖F.T g z c.val‖ • F.synth (g +ᵥ z) (F.directionMap g z c).val = lab g (F.synth z c.val) := by
  rw [← map_smul,F.directionMap_val,norm_smul_normalize,F.shift]

/-- No continuity on the base: this is continuity in the fit variable only. -/
theorem ProfileFrame.continuous_direction_read (z : Ω) (s : Motion.FlagSlot) :
    Continuous fun c : Directions r => F.synth z c.val s :=
  (continuous_apply s).comp ((F.synth z).continuous_of_finiteDimensional.comp continuous_subtype_val)

end
end E101.Bundle
