import Submission.Basic

/-! # Finite scale selection by decay of total mass

If every parent is light, descendants lose a factor `η` in mass per level.
In an additive energy estimate one can bound the loss terms using just
non-increase of mass. No choice of compatible partitions of different
parents is necessary.
-/
namespace EG.Hierarchy
open Finset
open scoped BigOperators

/-- Backwards energy estimate for a forest of depth `J` with light offspring. -/
theorem decay_of_light_children {ι : Type*} {J : ℕ} {n δ η : ℝ} (hn : 0 ≤ n)
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hη₁ : η ≤ 1) (valid : ℕ → ι → Prop)
    (mass en : ι → ℝ) (hm : ∀ x, 0 ≤ mass x)
    (terminal : ∀ x, valid J x → en x ≤ n * mass x)
    (step : ∀ j < J, ∀ x, valid j x → ∃ K : Finset ι,
      (∀ y ∈ K, valid (j+1) y) ∧ (∑ y ∈ K, mass y) ≤ η * mass x ∧
      en x ≤ (∑ y ∈ K, en y) + δ * mass x) {j k : ℕ} (hjk : j+k=J) {x : ι}
    (hx : valid j x) : en x ≤ ((k:ℝ)*δ + n*η^k)*mass x := by
  induction k generalizing j x with
  | zero => have hj : j = J := by omega
            subst j; simpa using terminal x hx
  | succ k ih =>
    obtain ⟨K,hK,hl,he⟩ := step j (by omega) x hx
    have hcap : ((k:ℝ)*δ)*η ≤ k*δ := mul_le_of_le_one_right (by positivity) hη₁
    have h₁ := sum_le_sum fun y hy => ih (show j+1+k=J by omega) (hK y hy)
    rw [← mul_sum] at h₁
    have h₂ := mul_le_mul_of_nonneg_left hl (show 0 ≤ (k:ℝ)*δ + n*η^k by positivity)
    rw [Nat.cast_succ,pow_succ]; linarith only [he,h₁,h₂,mul_le_mul_of_nonneg_right hcap (hm x)]

end EG.Hierarchy
