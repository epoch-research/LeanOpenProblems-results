import Submission.MovingMean
import Submission.ChosenMeanGeo
import Submission.ChosenPhysicalLaws
import Submission.FundedActivity

/-! # Canonical near-row expectations on a single funded chart

The statements refer to the very same clipped probability used in the final random set.
No additional analytic, stage or tile hypotheses remain. -/

namespace Erdos66.Roll.Funding.Chosen
open Filter Finset Kernel WindowProduct Real ChartMean
open scoped Topology

variable {D : ℕ → ℕ} {extra : (ℕ → ℕ) → ℕ → ℝ} {floor : ℕ}
variable (a : Chosen D guardNat rawTol extra floor)
noncomputable section

def center16 (C : ℕ) (n : ℕ) : ℝ :=
  Frozen.fakeMean (a.chart C) (Activity.prob (a.chart C) model) (fun _ _ => 1) n

def marked16 (C : ℕ) (n : ℕ) : ℝ :=
  Frozen.fakeMean (a.chart C) (Activity.prob (a.chart C) model) (heavyFlag (a.chart C) (tileRaw a.tile)) n

/-- Full expected near representation profile and amplified rare interactions. -/
theorem deterministic_means {C : ℕ} (hC : 2 ≤ C) :
    Tendsto (fun n : ℕ => a.center16 C n / log n) atTop (𝓝 (1/4 : ℝ)) ∧
    ∀ A : ℝ, Tendsto (fun n : ℕ => exp (A * (2 : ℝ) ^ maxWidth (a.level ((a.chart C).stage n))) *
          a.marked16 C n / log n) atTop (𝓝 0) := by
  apply MovingMean.limits (a.chart C) (tileRaw a.tile) a.level a.level (a.physicalLaws C) a.level_tendsto _
    (a.activity_reserve (show 0 < C by omega)) (a.frozen_separation hC)
  apply Filter.Eventually.of_forall; intro k u v
  exact a.near_common_bounds (j := side k v) C (by cases u <;> simp [side])

private theorem uniform_bound16 (C : ℕ) {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ᶠ n : ℕ in atTop, f n / log n ≤ B) :
    ∀ᶠ k : ℕ in atTop, ∀ n ∈ Ico ((a.chart C).place k) ((a.chart C).place (k+1)),
      f n ≤ 2*B*log ((a.chart C).place k) := by
  let c := a.chart C
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [c.strictMono_place.tendsto_atTop.eventually_ge_atTop (max N 2), a.eventually_log_place_succ_le_two C]
    with k hk hu n hn
  have hn' := mem_Ico.mp hn
  change max N 2 ≤ c.place k at hk
  change c.place k ≤ n ∧ n < c.place (k+1) at hn'
  have hn2 : 1 < n := by omega
  have hlog := Real.log_pos (by exact_mod_cast hn2 : 1 < (n:ℝ))
  have hupper := (Real.log_le_log (by positivity : 0 < (n:ℝ)) (by exact_mod_cast hn'.2.le : (n:ℝ) ≤ c.place (k+1))).trans hu
  have hl := (div_le_iff₀ hlog).mp (hN n (by omega))
  linarith [mul_le_mul_of_nonneg_left hupper hB]

/-- Inputs to the uniform stage concentration estimates. For the ordered-pair
matrix with doubled off-diagonal entries the row cap is `2^(maxWidth+1)`. -/
theorem uniform_deterministic_means {C : ℕ} (hC : 2 ≤ C) :
    (∀ᶠ k : ℕ in atTop, ∀ n ∈ Ico ((a.chart C).place k) ((a.chart C).place (k+1)),
      a.center16 C n ≤ log ((a.chart C).place k)) ∧
    ∀ (A : ℝ) {η : ℝ}, 0 < η → ∀ᶠ k : ℕ in atTop, ∀ n ∈ Ico ((a.chart C).place k) ((a.chart C).place (k+1)),
      a.marked16 C n * exp (A * (2 : ℝ) ^ (maxWidth (a.level k) + 1)) ≤ η * log ((a.chart C).place k) := by
  have hs := a.deterministic_means hC
  constructor
  · simpa only [show (2:ℝ)*(1/2)=1 by norm_num,one_mul] using
      a.uniform_bound16 C (by norm_num : (0:ℝ) ≤ 1/2) (hs.1.eventually_le_const (by norm_num : (1/4:ℝ)<1/2))
  · intro A η hη
    have h := a.uniform_bound16 C (by linarith : 0 ≤ η/2)
      ((hs.2 (A*2)).eventually_le_const (show (0:ℝ) < η/2 by linarith))
    filter_upwards [h] with k hk n hn
    have hn' := mem_Ico.mp hn
    have e := ((a.chart C).stage_eq_iff ((a.chart C).place_pos _ |>.trans_le hn'.1)).2 hn'
    specialize hk n hn
    rw [e] at hk; rw [pow_succ,show A*(2^(maxWidth (a.level k))*2) = A*2*2^(maxWidth (a.level k)) by ring]
    linarith

end
end Erdos66.Roll.Funding.Chosen
