import Submission.HN.HNM.MinAverage

/-! # Vanishing integrated conflict is exactly clearance of the positive set -/
open Set MeasureTheory Filter Topology

namespace HNM.Profiles
noncomputable section

theorem avg_energy_zero_iff (S : CircleLaw) {f : ℂ → ℝ} {C : ℝ}
    (hf : Measurable f) (hi : Integrable f) (bf : ∀ x, ‖f x‖ ≤ C) (hf₀ : ∀ x, 0 ≤ f x) :
    (∫ x, f x * avg S f x) = 0 ↔ Clear S {x | 0 < f x} := by
  let D (u x : ℂ) := f x * f (x+u)
  have hp : Integrable (fun p : ℂ × ℂ => D p.2 p.1) (volume.prod S.σ) :=
    (hi.comp_fst S.σ).mul_bdd (hf.comp measurable_add).aestronglyMeasurable (.of_forall fun p => bf (p.1+p.2))
  have di (u) : Integrable (D u) := hi.mul_bdd (hf.comp (measurable_id.add measurable_const)).aestronglyMeasurable
    (.of_forall fun x => bf (x+u))
  have dn (u x) : 0 ≤ D u x := mul_nonneg (hf₀ _) (hf₀ _)
  have step (u x) : D u x = 0 ↔ ¬ (0 < f x ∧ 0 < f (x+u)) := by
    refine ⟨fun h ⟨a,b⟩ => (mul_pos a b).ne' h, fun h => ?_⟩
    by_cases hx : 0 < f x
    · exact mul_eq_zero_of_right _ (le_antisymm (not_lt.1 (fun hy => h ⟨hx, hy⟩)) (hf₀ _))
    · exact mul_eq_zero_of_left (le_antisymm (not_lt.1 hx) (hf₀ _)) _
  rw [avg_swap S hi hf bf]
  change (∫ u, (∫ x, D u x) ∂S.σ) = 0 ↔ _
  rw [integral_eq_zero_iff_of_nonneg_ae (.of_forall fun u => integral_nonneg (dn u)) hp.integral_prod_right]
  apply eventually_congr
  filter_upwards with u
  change (∫ x, D u x) = 0 ↔ ∀ᵐ x ∂(volume : Measure ℂ), ¬ (0 < f x ∧ 0 < f (x+u))
  rw [integral_eq_zero_iff_of_nonneg_ae (.of_forall (dn u)) (di u)]
  exact eventually_congr (.of_forall (step u))

end
end HNM.Profiles
