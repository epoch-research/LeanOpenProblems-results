import Submission.NumRoot

/-! # Public root certificate for the 168-point configuration -/

namespace E97Cert

/-- The certified root also lies in the larger `2⁻⁴⁸` box used by the geometry. -/
theorem root_exists : ∃ z : Fin 56 → ℝ,
    (∀ i, |z i - (C i : ℝ) / (2 ^ 96)| ≤ (1 : ℝ) / 2 ^ 48) ∧
    ∀ r, (∑ k, (H r k : ℝ) * z k)^2 + 3 * (∑ k, (L r k : ℝ) * z k)^2 = 4 := by
  obtain ⟨z, hz, heq⟩ := root168
  exact ⟨z, fun i ↦ (hz i).trans (by norm_num), heq⟩

end E97Cert
