import Submission.SplitBudgets
import Submission.Interfaces

/-! # From a quantitative finite lower bound to the primary terminal interface

The form is arbitrary. The premise uses the actual f299 list, coefficient mass, parity score
and argument order, and the quantitative right side of the finite split-frame lower bound.
There is no dependency on a particular construction of the form or a chirp expansion.
-/

namespace Erdos773.SplitPSD
open Filter
noncomputable section

/-- The finite estimate before error absorption, in f299's formal order `f,g,f,g`.
This is a hypothesis on the form; no analytic comparison is assumed by the numerical module. -/
def FiniteDensityLower {n : ℕ} (Q : Clip.FourForm (Fin n)) (a b : ℝ) (j l : ℕ) (e : ℝ) : Prop :=
  ∀ u v : Terminal.Model n, Clip.coeffMass u ≤ b → Clip.coeffMass v ≤ b →
    ((n : ℝ) / a)^2 ≤ Terminal.parityScore (Clip.synthesis u) (Clip.synthesis v) →
    let R := 10 * Real.log (20 * (n : ℝ) + 2) * b
    1 / (625 * a^4) - 2*R^2*e - R^4*e - b^4 * (1 / (j : ℝ) + 16 / (l : ℝ)) ≤
      Q (Clip.synthesis u) (Clip.synthesis v) (Clip.synthesis u) (Clip.synthesis v)

/-- A finite bound and matching numeric budgets imply literal `Terminal.StructuredPositive`
with the same constant `1000` for *all* slow `A,B`. The errors may be chosen after `A,B`. -/
theorem structuredPositive_of_finite {N J L : ℕ → ℕ} {Q : Terminal.Forms N}
    (h : ∀ A B : ℕ → ℝ, Slow N A → Slow N B → ∀ᶠ k in atTop, ∃ e : ℝ,
      DensityBudgets (N k) (A k) (B k) (J k) (L k) e ∧
      FiniteDensityLower (Q k) (A k) (B k) (J k) (L k) e) : Terminal.StructuredPositive Q := by
  refine ⟨1000, by norm_num, ?_⟩
  intro A B hA hB
  filter_upwards [h A B hA hB, hA.one_le, hB.one_le] with k hk ha hb
  obtain ⟨e, hnum, hfin⟩ := hk
  exact fun u v hu hv hs => hnum.close ha hb (hfin u v hu hv hs)

/-- Fixed-scale, fixed-power entry point. The finite estimate is needed only eventually,
after arbitrary exceptional initial indices. Its constant and the two losses are explicit. -/
theorem structuredPositive_of_finite_pow {M J : ℕ → ℕ} {Q : Terminal.Forms (fun k => M k^1000)}
    (hM : Tendsto M atTop atTop) (hJ : Slow (fun k => M k^1000) (fun k => (M k : ℝ) / (J k : ℝ)))
    {σ : ℝ} (hσ : 0 < σ)
    (hfinite : ∀ᶠ k in atTop, ∀ a b : ℝ, 1 ≤ a → 1 ≤ b →
      FiniteDensityLower (Q k) a b (J k) (M k^999) (2 * ((M k^1000 : ℕ) : ℝ)^(-σ))) :
    Terminal.StructuredPositive Q := by
  apply structuredPositive_of_finite (J := J) (L := fun k => M k^999)
  intro A B hA hB
  filter_upwards [eventually_density_budgets hM hA hB hJ hσ, hfinite, hA.one_le, hB.one_le]
    with k hn hf ha hb using ⟨_, hn, hf _ _ ha hb⟩

/-- If the finite comparison rule gives any *requested* slow reciprocal, request the explicit
`densityTarget` after `A,B` are known. There is no need for a fixed-power estimate on the atoms. -/
theorem structuredPositive_of_finite_target {N M J L : ℕ → ℕ} {Q : Terminal.Forms N}
    (hN : Tendsto N atTop atTop) (hJ : Slow N (fun k => (M k : ℝ) / (J k : ℝ)))
    {τ : ℝ} (hτ : 0 < τ) (hsize : ∀ᶠ k in atTop, (N k : ℝ)^τ ≤ M k ∧ (N k : ℝ)^τ ≤ L k)
    (rule : ∀ T : ℕ → ℝ, Slow N T → ∀ᶠ k in atTop, ∀ a b : ℝ, 1 ≤ a → 1 ≤ b →
      FiniteDensityLower (Q k) a b (J k) (L k) (1 / T k)) : Terminal.StructuredPositive Q := by
  apply structuredPositive_of_finite (J := J) (L := L)
  intro A B hA hB
  filter_upwards [eventually_density_budgets_of_target hN hA hB hJ hτ hsize,
    rule _ (slow_densityTarget hN hA hB), hA.one_le, hB.one_le] with k hn hf ha hb
  exact ⟨_, hn _ le_rfl, hf _ _ ha hb⟩

end
end Erdos773.SplitPSD
