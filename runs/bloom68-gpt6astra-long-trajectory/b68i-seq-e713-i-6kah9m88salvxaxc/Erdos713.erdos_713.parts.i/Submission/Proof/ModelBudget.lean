import Submission.Proof.ContextBudget
import Submission.Proof.ModelConversion

/-! Quantitative critical transfer from the ACTUAL Q budget and degree identity.
No source freeness or supplied energy/moment identity is a premise. -/
open Finset
open scoped BigOperators
set_option maxHeartbeats 0

namespace TripleCore

/-- Original R97 repair constant, without enlargement. -/
theorem repairModulus_nonneg (R : ℕ) : 0 ≤ repairModulus R := by
  unfold repairModulus incidenceB
  positivity

/-- Positive at every rank used by the triple-core theorem. -/
theorem repairModulus_pos {R : ℕ} (hR : 3 ≤ R) : 0 < repairModulus R := by
  have h := incidenceA_le_incidenceB hR
  have ha : 0 < incidenceA R := by unfold incidenceA; positivity
  unfold repairModulus
  linarith

noncomputable def criticalMu (n : ℕ) : ℝ := Real.sqrt (3 * (n : ℝ))
noncomputable def densityScale (n : ℕ) : ℝ := (n : ℝ) ^ (3/2 : ℝ)

@[simp] theorem densityScale_eq (n : ℕ) : densityScale n = (n : ℝ) * Real.sqrt (n : ℝ) :=
  Finite713.R87.nat_three_halves n

theorem criticalMu_eq (n : ℕ) : criticalMu n = Real.sqrt 3 * Real.sqrt (n : ℝ) := by
  exact Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) _

theorem criticalMu_sq (n : ℕ) : criticalMu n ^ 2 = 3 * (n : ℝ) :=
  Real.sq_sqrt (by positivity)

theorem criticalMu_pos {n : ℕ} (hn : 0 < n) : 0 < criticalMu n := by
  unfold criticalMu
  positivity

theorem criticalMu_scale (n : ℕ) :
    criticalMu n * densityScale n = Real.sqrt 3 * (n : ℝ)^2 := by
  rw [criticalMu_eq, densityScale_eq]
  calc
    _ = Real.sqrt 3 * (n : ℝ) * (Real.sqrt (n : ℝ))^2 := by ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]; ring

theorem sqrt_scale (n : ℕ) : Real.sqrt (n : ℝ) * densityScale n = (n : ℝ)^2 := by
  rw [densityScale_eq]
  calc
    _ = (n : ℝ) * (Real.sqrt (n : ℝ))^2 := by ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]; ring

/-- Exact density normalization, valid also at n=0. -/
theorem critical_peak_identity (n : ℕ) :
    4 * criticalMu n * (Real.sqrt 3 / 2 * densityScale n) = 6 * (n : ℝ)^2 := by
  calc
    _ = 2 * Real.sqrt 3 * (criticalMu n * densityScale n) := by ring
    _ = _ := by rw [criticalMu_scale]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem square_div_mu {n : ℕ} (hn : 0 < n) :
    (n : ℝ)^2 / criticalMu n = densityScale n / Real.sqrt 3 := by
  have hs : 0 < Real.sqrt (3 : ℝ) := by positivity
  apply (div_eq_div_iff (criticalMu_pos hn).ne' hs.ne').mpr
  nlinarith only [criticalMu_scale n]

/-- Exact conversion of a quadratic error to the normalized model-loss coefficient. -/
theorem normalize_quadratic {n : ℕ} (hn : 0 < n) (R : ℕ) (d : ℝ) :
    repairModulus R * ((n : ℝ)^2 * d) / criticalMu n =
      (repairModulus R / Real.sqrt 3 * d) * densityScale n := by
  calc
    _ = repairModulus R * d * ((n : ℝ)^2 / criticalMu n) := by ring
    _ = _ := by rw [square_div_mu hn]; ring

namespace Actual
open ActualContext GraphRepair
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (J H : SimpleGraph V) [DecidableRel J.Adj] [DecidableRel H.Adj]

omit [DecidableEq V] in
/-- Expand the genuine degree variance using the original edge count. -/
theorem degreeVariance_identity (μ : ℝ) :
    degreeVariance J μ = (∑ x : V, (J.degree x : ℝ)^2) -
      4 * μ * (J.edgeFinset.card : ℝ) + (Fintype.card V : ℝ) * μ^2 := by
  have hd : (∑ x : V, (J.degree x : ℝ)) = 2 * (J.edgeFinset.card : ℝ) := by
    exact_mod_cast J.sum_degrees_eq_twice_card_edges
  unfold degreeVariance
  simp_rw [sub_sq]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
    sum_const, card_univ, nsmul_eq_mul]
  rw [hd]
  ring

/-- Exact identity BEFORE any upper estimate: all Q,N,P are the actual contexts. -/
theorem variance_moment_identity (h : LocallyClustered J H) (μ : ℝ) :
    degreeVariance J μ + (N3 J H : ℝ) + (P3 J H : ℝ) =
      3 * (Q J H : ℝ) + 2 * (P3 J H : ℝ) -
        4 * μ * (J.edgeFinset.card : ℝ) + (Fintype.card V : ℝ) * μ^2 := by
  rw [degreeVariance_identity]
  linarith [moment_identity_real J H h]

/-- R97 (0.3), including its exact finite correction -3n. Neither a
regularity hypothesis nor a supplied scalar Q bound is used. n=0 is allowed. -/
theorem critical_energy_bound (h : LocallyClustered J H) {R : ℕ} (hr : RankBound J H R) :
    degreeVariance J (criticalMu (Fintype.card V)) + (N3 J H : ℝ) + (P3 J H : ℝ) ≤
      4 * criticalMu (Fintype.card V) *
        (Real.sqrt 3 / 2 * densityScale (Fintype.card V) - (J.edgeFinset.card : ℝ)) +
      12 * (lightCount J H : ℝ) + 2 * (P3 J H : ℝ) +
      6 * R * (J.edgeFinset.card : ℝ) - 3 * Fintype.card V := by
  rw [variance_moment_identity J H h, criticalMu_sq, mul_sub, critical_peak_identity]
  nlinarith only [Q_budget_real J H h hr]

/-- Consequently a negative right-hand critical budget cannot occur for an
actual locally clustered rank-bounded graph, even at zero order. -/
theorem critical_budget_nonneg (h : LocallyClustered J H) {R : ℕ} (hr : RankBound J H R) :
    0 ≤ 4 * criticalMu (Fintype.card V) *
        (Real.sqrt 3 / 2 * densityScale (Fintype.card V) - (J.edgeFinset.card : ℝ)) +
      12 * (lightCount J H : ℝ) + 2 * (P3 J H : ℝ) +
      6 * R * (J.edgeFinset.card : ℝ) - 3 * Fintype.card V := by
  have hv : 0 ≤ degreeVariance J (criticalMu (Fintype.card V)) :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  have hn : (0 : ℝ) ≤ N3 J H := Nat.cast_nonneg _
  have hp : (0 : ℝ) ≤ P3 J H := Nat.cast_nonneg _
  linarith [critical_energy_bound J H h hr]

end Actual

/-- The finite paid-loss coefficient from R97 §6.1. Its tail retains the
explicit edge upper coefficient C; no upper theorem is silently assumed. -/
noncomputable def modelLoss (R n : ℕ) (δ b lam p C : ℝ) : ℝ :=
  b + (repairModulus R / Real.sqrt 3) *
    (4 * Real.sqrt 3 * (δ+b) + 12*lam + 2*p + 6*R*C / Real.sqrt (n : ℝ))

/-- The base has n/3 vertices, so the weak Xi coefficient is (4lam+Rp)/9. -/
noncomputable def modelXi (R : ℕ) (lam p : ℝ) : ℝ := (4*lam + R*p)/9

end TripleCore
