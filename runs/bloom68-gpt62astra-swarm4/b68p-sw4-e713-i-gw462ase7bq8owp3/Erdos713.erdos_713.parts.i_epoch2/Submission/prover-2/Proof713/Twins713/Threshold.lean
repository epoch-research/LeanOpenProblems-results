import Submission.Proof713.Twins713.ThresholdLimit

/-!
# A near-cap threshold on the full graph sequence

At index `k`, test the tolerances `1/(m+1)` for `m ≤ k`. Choose the largest `m`
whose candidate threshold retains density at least `1 - 1/(m+1)`. Every fixed
`m` passes eventually, so the chosen precisions tend to infinity on the original
sequence. Neither a common rate of convergence in the loose-count hypothesis
nor passage to a subsequence is needed.
-/

namespace Erdos713.Twins
open Filter Finset SimpleGraph
open scoped Classical Topology
noncomputable section
variable {n : ℕ → ℕ}

namespace Threshold

private def tolerance (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
private theorem tolerance_pos (m : ℕ) : 0 < tolerance m := Nat.one_div_pos_of_nat

private def Pass (G : (k : ℕ) → SimpleGraph (Fin (n k))) (D : ℕ → ℕ) (k m : ℕ) : Prop :=
  1 - tolerance m ≤ (#(goodPairs (G k) (candidate (n k) (D k) (tolerance m))) : ℝ) / (n k : ℝ)^2

private def level (G : (k : ℕ) → SimpleGraph (Fin (n k))) (D : ℕ → ℕ) (k : ℕ) : ℕ :=
  Nat.findGreatest (Pass G D k) k

/-- A specific integer threshold at every index, defined even for the initial
empty graphs. Its construction uses only the given graph sequence and cap. -/
def selected (G : (k : ℕ) → SimpleGraph (Fin (n k))) (D : ℕ → ℕ) (k : ℕ) : ℕ :=
  candidate (n k) (D k) (tolerance (level G D k))

theorem selected_le_cap (G : (k : ℕ) → SimpleGraph (Fin (n k))) (D : ℕ → ℕ) (k : ℕ) :
    selected G D k ≤ D k := by
  have hp := tolerance_pos (level G D k)
  exact Nat.ceil_le.mpr (sub_le_self _ (by positivity))

private theorem pass_level (G : (k : ℕ) → SimpleGraph (Fin (n k))) (D : ℕ → ℕ) (k : ℕ) :
    Pass G D k (level G D k) := by
  apply Nat.findGreatest_spec (P := Pass G D k) (Nat.zero_le k)
  simp only [Pass, tolerance, Nat.cast_zero, zero_add, div_one, sub_self]
  positivity

end Threshold

namespace ThresholdHypotheses
open Threshold
variable {G : (k : ℕ) → SimpleGraph (Fin (n k))} [∀ k, DecidableRel (G k).Adj]
variable {D : ℕ → ℕ} (H : ThresholdHypotheses G D)
include H

/-- Both limits for the same specified threshold `Threshold.selected G D`. -/
theorem selected_limits :
    Tendsto (fun k ↦ (selected G D k : ℝ) / √(n k)) atTop (𝓝 (√2)) ∧
    Tendsto (fun k ↦ (#(goodPairs (G k) (selected G D k)) : ℝ) / (n k : ℝ)^2) atTop (𝓝 1) := by
  have hpass (m : ℕ) : ∀ᶠ k in atTop, Pass G D k m := by
    have hlt : 1 - tolerance m < 1 := sub_lt_self 1 (tolerance_pos m)
    exact ((H.fixed_tolerance _ (tolerance_pos m)).eventually_const_lt hlt).mono fun _ h ↦ h.le
  have hlevel : Tendsto (level G D) atTop atTop := by
    refine tendsto_atTop.2 fun m ↦ ?_
    filter_upwards [eventually_ge_atTop m, hpass m] with k hmk hk
    exact Nat.le_findGreatest (P := Pass G D k) hmk hk
  have htol : Tendsto (fun k ↦ tolerance (level G D k)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hlevel
  constructor
  · have hlo := H.cap_lim.sub (htol.const_mul 2)
    simp only [mul_zero, sub_zero] at hlo
    apply hlo.squeeze' H.cap_lim _ (.of_forall fun k ↦
      div_le_div_of_nonneg_right (by exact_mod_cast selected_le_cap G D k) (Real.sqrt_nonneg _))
    filter_upwards [H.eventually_order_pos] with k hn
    have hs := Real.sqrt_pos.mpr hn
    calc
      _ = ((D k : ℝ) - 2 * tolerance (level G D k) * √(n k)) / √(n k) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (Nat.le_ceil _) hs.le
  · have hlo := (tendsto_const_nhds (x := (1 : ℝ))).sub htol
    simp only [sub_zero] at hlo
    exact hlo.squeeze' tendsto_const_nhds (.of_forall (pass_level G D))
      (.of_forall fun k ↦ good_ratio_le_one (G k) _)

end ThresholdHypotheses

/-- Unbundled extraction theorem. Both conclusions hold along `atTop` in the
original index `k`, and no degree cap is required at exceptional initial indices. -/
theorem threshold_sequence (G : (k : ℕ) → SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj]
    (D : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hF : Tendsto (fun k ↦ (#(flags (G k)) : ℝ) / ((n k : ℝ) * √(n k))) atTop (𝓝 (√2)))
    (hB : Tendsto (fun k ↦ (excess (G k) 2 : ℝ) / (n k : ℝ)^2) atTop (𝓝 0))
    (hD : Tendsto (fun k ↦ (D k : ℝ) / √(n k)) atTop (𝓝 (√2)))
    (hd : ∀ᶠ k in atTop, ∀ x, (G k).degree x ≤ D k)
    (hl : ∀ δ : ℝ, 0 < δ → Tendsto (fun k ↦ (looseCount (G k) δ : ℝ) / (n k : ℝ)^2) atTop (𝓝 0)) :
    ∃ t : ℕ → ℕ, Tendsto (fun k ↦ (t k : ℝ) / √(n k)) atTop (𝓝 (√2)) ∧
      Tendsto (fun k ↦ (#(goodPairs (G k) (t k)) : ℝ) / (n k : ℝ)^2) atTop (𝓝 1) :=
  ⟨Threshold.selected G D, (ThresholdHypotheses.selected_limits (D := D) ⟨hn, hF, hB, hD, hd, hl⟩)⟩

end
end Erdos713.Twins
