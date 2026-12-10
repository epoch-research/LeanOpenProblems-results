import Submission.Proof.CoreBridgeInput

/-! The REAL R135 retuning schedule pays the new near-full chronology.
R_m=m, then the SINGLE-weak cap, then K_m, then all order cutoffs.
The extra cutoffs are numeric and host-uniform; no new graph oracle is used. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace CoreBridge
open Filter
open scoped Classical Topology
universe u
noncomputable section
namespace Schedule
variable {D σ₀ k : ℝ} (T : Retune713.Schedule.{u} D σ₀ k)

def geometryEnvelope (n : ℕ) : ℝ :=
  SquareCore.geometricGuard n D k (Retune713.sigma σ₀) (T.index n) SquareCore.forbiddenBudget

def lossEnvelope (n : ℕ) : ℝ := (9/7:ℝ)*(T.coverageEnvelope n + geometryEnvelope T n)

theorem geometryEnvelope_tendsto : Tendsto (geometryEnvelope T) atTop (𝓝 0) :=
  SquareCore.geometricGuard_tendsto_zero D k (Retune713.sigma σ₀) SquareCore.forbiddenBudget
    (fun n => (T.index n:ℝ)) T.index_cast_tendsto

theorem lossEnvelope_tendsto : Tendsto (lossEnvelope T) atTop (𝓝 0) := by
  change Tendsto (fun n => (9/7:ℝ)*(T.coverageEnvelope n + geometryEnvelope T n)) atTop (𝓝 0)
  simpa only [zero_add,mul_zero] using
    (T.coverageEnvelope_tendsto.add (geometryEnvelope_tendsto T)).const_mul (9/7:ℝ)

/-- Only numeric finite guards; no supplied graph, ledger, product, or run. -/
structure Guards (ε : ℝ) (n : ℕ) : Prop where
  coverage_small : T.coverageEnvelope n ≤ 1/8
  geometry_small : geometryEnvelope T n ≤ 1/8
  loss_small : lossEnvelope T n ≤ ε
  beta_small : T.betaEnvelope n ≤ ε
  wide : (SquareCore.forbiddenBudget:ℝ)+30 <
    (SquareCore.alpha*Retune713.theta D σ₀/k)*(n:ℝ)^SquareCore.xi
  large : (128:ℝ)*(SquareCore.forbiddenBudget+30) ≤ (T.index n:ℝ)

theorem eventual_guards (hD : 0 < D) (hσ : 0 < σ₀) (hk : 0 < k)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, Guards T ε n := by
  have hc := T.coverageEnvelope_tendsto.eventually
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/8))
  have hg := (geometryEnvelope_tendsto T).eventually
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/8))
  have hl := (lossEnvelope_tendsto T).eventually (eventually_lt_nhds hε)
  have hb := T.betaEnvelope_tendsto.eventually (eventually_lt_nhds hε)
  have hp : Tendsto (fun n : ℕ => (n:ℝ)^SquareCore.xi) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [SquareCore.xi] : 0 < SquareCore.xi)).comp
      tendsto_natCast_atTop_atTop
  have hcoef : 0 < SquareCore.alpha*Retune713.theta D σ₀/k := by
    dsimp [SquareCore.alpha,Retune713.theta]
    positivity
  have hd : Tendsto (fun n : ℕ =>
      (SquareCore.alpha*Retune713.theta D σ₀/k)*(n:ℝ)^SquareCore.xi) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hcoef).mpr hp
  have hw := hd.eventually (eventually_gt_atTop ((SquareCore.forbiddenBudget:ℝ)+30))
  have hr := T.index_cast_tendsto.eventually
    (eventually_ge_atTop ((128:ℝ)*(SquareCore.forbiddenBudget+30)))
  filter_upwards [hc,hg,hl,hb,hw,hr] with n hc hg hl hb hw hr
  exact ⟨hc.le,hg.le,hl.le,hb.le,hw,hr⟩
end Schedule
end
end CoreBridge
