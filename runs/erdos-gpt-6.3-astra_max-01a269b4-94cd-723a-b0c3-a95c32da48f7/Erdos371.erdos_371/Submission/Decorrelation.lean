import Submission.Transfer
import Submission.Unmasked

/-!
# Correlations of the centered smooth indicator at shift one

`X` tends to infinity *after* fixing all the auxiliary dilations. Thus
smoothness cutoffs at least `X^a` eventually give exact dilation invariance.
-/
noncomputable section
namespace ET
open Filter Transfer

lemma stable_smooth (z : ℕ) : Stable z (smooth z) := by
  intro p hp hpz n
  simpa [centered] using ST.centered_stable 1 z p hp hpz n

/-- Uniform in both thresholds in the power range. -/
theorem decorrelation (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ y z : ℕ, (X:ℝ)^a ≤ y → (X:ℝ)^a ≤ z →
      |corr X (centered X y) (smooth z) 1| ≤ ε := by
  let δ := ε / 7
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨v, ⟨Q, u, J, k, B, h⟩, hv⟩ :=
    ((Pad.parameters hd).and (unmasked a δ ha hd)).exists
  let P := shifts v
  have hH : 0 < mass P := zero_lt_one.trans_le h.mass_ge
  have hlarge := (tendsto_rpow_atTop ha).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hv, unweighted h hd,
    hlarge.eventually_ge_atTop ((period P:ℝ) * period Q)] with X hm ht hX
  intro y z hy hz
  have hi := invariant_of_stable h (hX.trans hy) (ST.centered_stable X y)
  have hj := invariant_of_stable h (hX.trans hz) (stable_smooth z)
  have h₁ := ht _ _ (ST.centered_bounded X y) (SM.abs_smooth z) hi hj
  have h₂ := hm _ hy _ (SM.abs_smooth z)
  let t := fun p : ℕ ↦ (1/(p:ℝ)) * corr (p*X) (centered X y) (smooth z) p
  have hs : |∑ p ∈ P, t p| ≤ δ * mass P := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    simp only [t, abs_mul, abs_div, abs_one, Nat.abs_cast]
    exact h₂
  refine (mul_le_mul_iff_right₀ hH).mp ?_
  rw [← abs_of_pos hH, ← abs_mul]
  calc
    _ ≤ |mass P * corr X (centered X y) (smooth z) 1 - ∑ p ∈ P, t p| + |∑ p ∈ P, t p| := by
      simpa using abs_sub_le (mass P * corr X (centered X y) (smooth z) 1) (∑ p ∈ P, t p) 0
    _ ≤ 6 * δ * mass P + δ * mass P := add_le_add h₁ hs
    _ ≤ _ := by unfold δ; rw [abs_of_pos hH]; exact le_of_eq (by ring)

end ET
