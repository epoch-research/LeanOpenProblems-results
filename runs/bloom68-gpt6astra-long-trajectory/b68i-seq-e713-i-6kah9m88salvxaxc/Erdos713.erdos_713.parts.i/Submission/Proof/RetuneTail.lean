import Submission.Proof.RetuneHigh

/-! The unchanged high exponent, with LOCAL hole bound ten; and the new
BOTH-diagonal midrange coverage, not the old neither-diagonal statement. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace Retune713
open Finset SimpleGraph Filter
open scoped Classical Topology
universe u
attribute [local instance] Classical.propDecidable
noncomputable section

namespace Schedule
variable {D σ₀ k : ℝ} (T : Schedule.{u} D σ₀ k)

theorem high_guards {n : ℕ} (hn : T.N 320 ≤ n) :
    20 ≤ highThreshold n ∧ (T.index n:ℝ) < highThreshold n := by
  have hm := T.index_positive hn
  have hmR : (320:ℝ) ≤ T.index n := Nat.cast_le.mpr hm
  have hg := (T.guards _ hm n (T.index_spec hn)).2.2.2.2.2.1
  constructor <;> linarith

def highEnvelope (n : ℕ) : ℝ := 280*T.betaEnvelope n + highError D σ₀ k n
def coverageEnvelope (n : ℕ) : ℝ := 1/(T.index n:ℝ)+T.highEnvelope n

theorem highEnvelope_tendsto : Tendsto T.highEnvelope atTop (𝓝 0) := by
  change Tendsto (fun n => 280*T.betaEnvelope n + highError D σ₀ k n) atTop (𝓝 0)
  simpa using (T.betaEnvelope_tendsto.const_mul 280).add (highError_tendsto D σ₀ k)

theorem coverageEnvelope_tendsto : Tendsto T.coverageEnvelope atTop (𝓝 0) := by
  have hi : Tendsto (fun n => 1/(T.index n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop T.index_cast_tendsto
  change Tendsto (fun n => 1/(T.index n:ℝ)+T.highEnvelope n) atTop (𝓝 0)
  simpa using hi.add T.highEnvelope_tendsto

end Schedule

namespace Normalization
variable {V : Type u} [Fintype V] {J : SimpleGraph V} {v : Balance713.SquareWeight J}
    {D σ₀ k u₀ : ℝ} (O : Normalization J v D σ₀ k u₀)

theorem high_endpoint_degree {a : Sym2 V → ℝ} (I : Input J v D σ₀ k a)
    (hk : 0 < k) (hn : 0 < Fintype.card V)
    (hguard : 20 ≤ highThreshold (Fintype.card V)) (x : V) :
    ((O.high (highThreshold (Fintype.card V))).degree x:ℝ) ≤
      (D/k)*(Fintype.card V:ℝ)^(2/568:ℝ) := by
  simpa only [high_degree_expression D k hn] using
    O.high_degree I hk hn _ (highThreshold_pos hn) hguard x

theorem high_endpoint_payment {a : Sym2 V → ℝ} (I : Input J v D σ₀ k a)
    (hk : 0 < k) (hn : 0 < Fintype.card V)
    (hguard : 20 ≤ highThreshold (Fintype.card V)) :
    O.highDemand (highThreshold (Fintype.card V)) ≤ 280*O.pack.beta*O.pack.mass +
      (87/4:ℝ)*(Fintype.card V:ℝ)*((highCap D k (Fintype.card V)).choose 71:ℝ) := by
  simpa only [high_degree_expression D k hn,highCap] using
    O.high_payment I hk hn _ (highThreshold_pos hn) hguard

/-- Source-own sector payment on the FINAL pack, with its FINAL beta. -/
theorem high_relative_beta {a : Sym2 V → ℝ} (I : Input J v D σ₀ k a)
    (hD : 0 < D) (hσ : 0 < σ₀) (hk : 0 < k) (hn : 0 < Fintype.card V)
    (hguard : 20 ≤ highThreshold (Fintype.card V)) :
    O.highDemand (highThreshold (Fintype.card V))/O.pack.mass ≤
      280*O.pack.beta + highError D σ₀ k (Fintype.card V) := by
  have hm : 0 < O.pack.mass := lt_of_lt_of_le
    (by dsimp [sigma,scale]; positivity : 0 < sigma σ₀*scale (Fintype.card V)) O.mass
  have hp := O.high_endpoint_payment I hk hn hguard
  have hex := high_exception_bound D σ₀ k hD hσ hk (by omega : 1 ≤ Fintype.card V)
  have hmass := mul_le_mul_of_nonneg_left O.mass (highError_nonneg D σ₀ k hD hσ hk (Fintype.card V))
  change highError D σ₀ k (Fintype.card V)*(sigma σ₀*scale (Fintype.card V)) ≤
    highError D σ₀ k (Fintype.card V)*O.pack.mass at hmass
  apply (div_le_iff₀ hm).2
  nlinarith only [hp,hex,hmass]

theorem high_relative_cap {a : Sym2 V → ℝ} (I : Input J v D σ₀ k a)
    (hD : 0 < D) (hσ : 0 < σ₀) (hk : 0 < k) (hn : 0 < Fintype.card V) (hu : 0 < u₀)
    (hguard : 20 ≤ highThreshold (Fintype.card V)) :
    O.highDemand (highThreshold (Fintype.card V))/O.pack.mass ≤
      280*(k*u₀/theta D σ₀) + highError D σ₀ k (Fintype.card V) := by
  have h := O.high_relative_beta I hD hσ hk hn hguard
  have hb := O.beta_bound hD hσ hk hn hu
  linarith

end Normalization

theorem scheduled_high_bound {V : Type u} [Fintype V] {D σ₀ k : ℝ}
    (T : Schedule.{u} D σ₀ k) {J : SimpleGraph V} {v : Balance713.SquareWeight J}
    {a : Sym2 V → ℝ} (I : Input J v D σ₀ k a)
    (hD : 0 < D) (hσ : 0 < σ₀) (hk : 0 < k) (hn : T.N 320 ≤ Fintype.card V)
    (O : Normalization J v D σ₀ k (T.cap (T.index (Fintype.card V)))) :
    O.highDemand (highThreshold (Fintype.card V))/O.pack.mass ≤ T.highEnvelope (Fintype.card V) := by
  have hnp : 0 < Fintype.card V := lt_of_lt_of_le (by have := T.le_N 320; omega) hn
  have hu := (T.choice _).cap_pos (T.index_positive hn)
  have hb : O.pack.beta ≤ T.betaEnvelope (Fintype.card V) := by
    apply (O.beta_bound hD hσ hk hnp hu).trans
    apply div_le_div_of_nonneg_right _ (by dsimp [theta]; positivity)
    calc
      _ ≤ k*(1/(T.index (Fintype.card V):ℝ)) :=
        mul_le_mul_of_nonneg_left (T.choice _).cap_le_index hk.le
      _ = _ := by dsimp [Schedule.rootEnvelope]; ring
  have hp := O.high_relative_beta I hD hσ hk hnp (T.high_guards hn).1
  change _ ≤ 280*T.betaEnvelope (Fintype.card V)+highError D σ₀ k (Fintype.card V)
  linarith

/-- Once-counted mass with at least ONE diagonal outside (m,H) is o(S).
Equivalently, BOTH diagonal normalizers are midrange on mass 1-o(1). -/
theorem scheduled_coverage_bound {V : Type u} [Fintype V] {D σ₀ k : ℝ}
    (T : Schedule.{u} D σ₀ k) {J : SimpleGraph V} {v : Balance713.SquareWeight J}
    {a : Sym2 V → ℝ} (I : Input J v D σ₀ k a)
    (hD : 0 < D) (hσ : 0 < σ₀) (hk : 0 < k) (hn : T.N 320 ≤ Fintype.card V)
    (O : Normalization J v D σ₀ k (T.cap (T.index (Fintype.card V)))) :
    O.bothBadMass (T.index (Fintype.card V)) (highThreshold (Fintype.card V)) / O.pack.mass ≤
      T.coverageEnvelope (Fintype.card V) := by
  calc
    _ ≤ (O.singleMass (T.index (Fintype.card V)) + O.highDemand (highThreshold (Fintype.card V)))/O.pack.mass :=
      div_le_div_of_nonneg_right (O.coverage _ _) O.pack.mass_nonneg
    _ = _ := add_div _ _ _
    _ ≤ _ := add_le_add (scheduled_single_bound T I hσ hn O)
      (scheduled_high_bound T I hD hσ hk hn O)

end
end Retune713
