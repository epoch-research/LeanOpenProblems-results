import Submission.NearBudget

/-! # Sublinear stage cost

Write `L[k] = log (c.place k)`. Since `commonHi k ≤ k`, the upper unmatched
length also pays for `L[k+1] - L[k]`. Thus no extra bound on radix growth
is needed to handle `η k * L[k+1]`.
-/

namespace Erdos66.Roll.Chart

open Filter
open scoped Topology

variable (c : Chart)

local notation "L[" j "]" => Real.log (c.place j)

private theorem logPlace_mono : Monotone (fun j => L[j]) := fun i _ hij =>
  Real.log_le_log (Nat.cast_pos.mpr (c.place_pos i))
    (Nat.cast_le.mpr (c.strictMono_place.monotone hij))

private theorem eventually_logPlace_pos : ∀ᶠ k : ℕ in atTop, 0 < L[k] := by
  filter_upwards [eventually_gt_atTop 0] with k hk
  have h : 1 < c.place k := by simpa only [place_zero] using c.strictMono_place hk
  exact Real.log_pos (by exact_mod_cast h)

private theorem commonHi_le_self (k : ℕ) : c.commonHi k ≤ k :=
  (min_le_left _ _).trans (c.hhi k)

/-- Ratio version: the two common unmatched lengths are `o(L[k])`. -/
theorem tendsto_stageCost_div_log_of_ratios {η : ℕ → ℝ}
    (hlo : Tendsto (fun k => L[c.commonLo k] / L[k]) atTop (𝓝 0))
    (hhi : Tendsto (fun k => (L[k+1] - L[c.commonHi k]) / L[k]) atTop (𝓝 0))
    (hη : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun k => c.stageCost k (η k) / L[k]) atTop (𝓝 0) := by
  have hm := logPlace_mono c
  have hstep : Tendsto (fun k => (L[k+1] - L[k]) / L[k]) atTop (𝓝 0) := by
    refine squeeze_zero ?_ ?_ hhi
    · exact fun k => div_nonneg (sub_nonneg.mpr (hm (Nat.le_succ k))) (Real.log_natCast_nonneg _)
    · exact fun k => div_le_div_of_nonneg_right (sub_le_sub_left (hm (commonHi_le_self c k)) _)
        (Real.log_natCast_nonneg _)
  have hsucc : Tendsto (fun k => L[k+1] / L[k]) atTop (𝓝 1) := by
    have h : Tendsto (fun k => (L[k+1] - L[k]) / L[k] + 1) atTop (𝓝 1) := by
      simpa only [zero_add] using hstep.add_const 1
    apply h.congr'
    filter_upwards [eventually_logPlace_pos c] with k hk
    rw [sub_div, div_self hk.ne', sub_add_cancel]
  simpa only [stageCost, add_div, mul_div_assoc, zero_add, zero_mul] using
    (hlo.add hhi).add (hη.mul hsucc)

/-- Adjacent-window criterion. The fixed constants can be different; take `A = 1`
for a lower-end budget `w k`. No sign assumptions on `η` or the constants are needed. -/
theorem tendsto_stageCost_div_log {w η : ℕ → ℝ} {A B : ℝ}
    (hw : Tendsto (fun k => w k / L[k]) atTop (𝓝 0))
    (hends : ∀ᶠ k : ℕ in atTop, ∀ i, i = k ∨ i = k-1 →
      L[c.lo i] ≤ A * w k ∧ L[k+1] - L[c.hi i] ≤ B * w k)
    (hη : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun k => c.stageCost k (η k) / L[k]) atTop (𝓝 0) := by
  have hm := logPlace_mono c
  have bound (f : ℕ → ℝ) (D : ℝ) (hf : ∀ k, 0 ≤ f k)
      (hD : ∀ᶠ k in atTop, f k ≤ D * w k) :
      Tendsto (fun k => f k / L[k]) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun k => D * w k / L[k]) ?_ ?_ ?_
    · exact Eventually.of_forall (fun k => div_nonneg (hf k) (Real.log_natCast_nonneg _))
    · exact hD.mono (fun _ hk => div_le_div_of_nonneg_right hk (Real.log_natCast_nonneg _))
    · simpa only [mul_div_assoc, mul_zero] using hw.const_mul D
  refine c.tendsto_stageCost_div_log_of_ratios (bound _ A (fun _ => Real.log_natCast_nonneg _) ?_)
    (bound _ B ?_ ?_) hη
  · filter_upwards [hends] with k hk
    change L[max (c.lo k) (c.lo (k-1))] ≤ A * w k
    rw [hm.map_max]
    exact max_le (hk k (Or.inl rfl)).1 (hk _ (Or.inr rfl)).1
  · intro k
    exact sub_nonneg.mpr (hm ((commonHi_le_self c k).trans (Nat.le_succ k)))
  · filter_upwards [hends] with k hk
    change L[k+1] - L[min (c.hi k) (c.hi (k-1))] ≤ B * w k
    rw [hm.map_min, sub_le_comm]
    exact le_min (sub_le_comm.mp (hk k (Or.inl rfl)).2) (sub_le_comm.mp (hk _ (Or.inr rfl)).2)

/-- Compose this bound with `sparse_stage_tests` to cap the test count for any `ε > 0`. -/
theorem eventually_exp_stageCost_le {η : ℕ → ℝ}
    (hcost : Tendsto (fun k => c.stageCost k (η k) / L[k]) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, Real.exp (c.stageCost k (η k)) ≤ Real.exp (ε * L[k]) := by
  filter_upwards [hcost.eventually_lt_const hε, eventually_logPlace_pos c] with k hk hpos
  exact Real.exp_le_exp.mpr ((div_lt_iff₀ hpos).mp hk).le

end Erdos66.Roll.Chart
