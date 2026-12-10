import Submission.E773.GramParityInv1

/-! The equal-parity inverse at the height chosen for the packet comparison. -/

namespace E773.Gram

/-- The `hParity` argument of `packet_mean_bound` at any larger height.
For `H = D ^ C`, take `hH := pow_le_pow_right₀ hDpos hC` with `0 < D` and `400 ≤ C`. -/
theorem packet_parity_input {Y D H : ℕ} (hY : 0 < Y) (hD : 2 ≤ D) (hH : D ^ 400 ≤ H)
    (b : Pair) (h : 1 / (D : ℝ) ≤ ‖parityTarget Y b‖) :
    (∃ r, fits Y H b r) ∧ Maj Y H 2 (tau b) := by
  obtain ⟨⟨r, hr, hσ, hp, hh⟩, q, hq, hqD, a, hτ⟩ := parityTarget_large_major hY hD h
  have hR : ((D ^ 400 : ℕ) : ℝ) ≤ H := Nat.cast_le.mpr hH
  exact ⟨⟨r, hr.trans hH, hσ.trans hR, hp.trans hR, hh.trans hR⟩,
    q, hq, hqD.trans hH, a, hτ.trans hR⟩

end E773.Gram
