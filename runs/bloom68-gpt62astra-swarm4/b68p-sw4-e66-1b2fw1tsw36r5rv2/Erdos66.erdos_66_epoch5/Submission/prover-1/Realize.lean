import Submission.Design
import Submission.Seed

/-! # Realization of scheduled designs by prime-field seeds -/

namespace Erdos66.Assembly

/-- The prime-field seed theorem supplies the local masks required by the design schedule. -/
theorem exists_design (E r : ℕ → ℕ) (hr : ∀ t, 0 < r t)
    (charge : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) : Nonempty (Design E r charge) := by
  apply design_of_local E r hr charge
  intro K h hh
  filter_upwards [RawMask.exists_seed K h hh] with x hx
  obtain ⟨p, L, hp, hlo, hhi, hL, hpal, hseed⟩ := hx
  exact ⟨p, ⟨L, hp, hL, hpal, hseed⟩, hlo.le, hhi.le⟩

end Erdos66.Assembly
