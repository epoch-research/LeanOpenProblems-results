import Submission.FarProfileMean
import Submission.FarProfileOld
import Submission.FarProfileNew
import Submission.FarBudgetSchedule

/-! # Far-row certificates for the actual funded chart -/

namespace Erdos66.Roll.FarProfile
open Finset Filter Real
variable {c : Chart} {k n : ℕ} {K X : ℝ}

theorem inputs (H : Profile c k n K X) :
    FarBounds.Inputs c k n (16 * log n * X) (4 * √(log n) * X) where
  mean := mean H
  old := oldRow H
  new := newRow H

variable {D guard : ℕ → ℕ} {err : ℕ → ℝ} {extra : (ℕ → ℕ) → ℕ → ℝ} {floor : ℕ}
variable (a : Funding.Chosen D guard err extra floor)

/-- Actual local physical rows on every sufficiently late target window. There is no
upper bound on the cost of the ABBA colour palette in the hypotheses of this estimate. -/
theorem chosen_rows (C : ℕ) (hd : ∀ r, (r+1)*r ≤ D r) :
    ∀ᶠ k in atTop, ∀ n ∈ (a.chart C).window k, FarBounds.Inputs (a.chart C) k n
      (16 * log n * FarBudgetSchedule.X a k) (4 * √(log n) * FarBudgetSchedule.X a k) := by
  filter_upwards [eventually_ge_atTop (3:ℕ)] with k hk n hn
  let c := a.chart C
  have hkn : k ≤ n := (c.strictMono_place.id_le k).trans (mem_Ico.mp hn).1
  have good (j : ℕ) := (a.supplied j).good
  apply inputs (K := (a.farXi k:ℝ))
  exact {
    kpos := by omega
    nge := hk.trans hkn
    target := hn
    cap := by exact_mod_cast a.two_le_farXi k
    localCap := fun l hl => FarCounts.caps_mono (FarLocal.caps (a.tile l) (good l))
      (by exact_mod_cast a.tileCost_le_farXi hl)
    cost := fun _ hi _ hj => FarBudgetSchedule.union_pow_le_X a C hd hi hj
    live := fun _ l _ => (a.tile l).radix_le_card_allowed_sq (good l) }

/-- The far-tail graph moment hypotheses, including the actual constants, with all
physical and schedule estimates discharged for one chosen chart. -/
theorem chosen_moments {C : ℕ} (hC : 1≤C) (hd : ∀ r,(r+1)*r ≤ D r)
    (hg : FarBudgetSchedule.Charged a) :
    ∀ᶠ k in atTop, ∀ n ∈ (a.chart C).window k, FarBounds.Moments (a.chart C) k n
      (exp (-(1/352:ℝ)*(a.chart C).scale k/a.level k)) (((a.chart C).scale k)^(3/5:ℝ)) :=
  FarBudgetSchedule.chosen_moments_log a hC hg (by norm_num) (by norm_num) (chosen_rows a C hd)

end Erdos66.Roll.FarProfile
