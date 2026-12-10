import Submission.Proof.GibbsPaid
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.Real.Sqrt

/-! R110 §3.2 constants. The density scale is n * sqrt n, with n the ORIGINAL
vertex count, including isolates. The floors are fixed before the construction. -/
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace Gibbs713
open Finset SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

def densityScale (V : Type u) [Fintype V] : ℝ :=
  Fintype.card V * Real.sqrt (Fintype.card V)

theorem physical_edges_le_of_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : ℝ) (hL : ∀ x, (G.degree x : ℝ) ≤ L) :
    (G.edgeFinset.card : ℝ) ≤ Fintype.card V * L / 2 := by
  have h : (∑ x, (G.degree x : ℝ)) ≤ ∑ _x : V, L := sum_le_sum (fun x _ => hL x)
  have hs : (∑ x, (G.degree x : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hs] at h
  simp only [sum_const, card_univ, nsmul_eq_mul] at h
  linarith

namespace NormalizedResidual
variable {G : SimpleGraph V} [DecidableRel G.Adj] {B : Finset (Sym2 V)}
  {b a c : ℝ} {w0 : SquareWeight G} (R : NormalizedResidual G B b w0 a c)

theorem load_budget (r : Rung V) : R.pack.load r ≤ w0.load r := by
  simpa only [SquareWeight.edgeLoad_mk] using R.budget s(r.1,r.2)

theorem original_budget (orig : Sym2 V → ℝ) (h : ∀ e, 2 * w0.edgeLoad e ≤ orig e) (e : Sym2 V) :
    2 * R.pack.edgeLoad e ≤ orig e := by linarith [R.budget e, h e]

theorem degree_bound (L : ℝ) (hL : ∀ x, (G.degree x : ℝ) ≤ L) (x : V) :
    (R.host.degree x : ℝ) ≤ L :=
  (Nat.cast_le.mpr (SimpleGraph.degree_le_of_le R.host_le)).trans (hL x)

/-- Every surviving edge is uniformly comparable with its old load when the
old physical load is at most 1/2. -/
theorem surviving_load_comparison (ha : 0 ≤ a) (hcap : ∀ e, w0.edgeLoad e ≤ 1/2)
    (e : Sym2 V) (he : 0 < R.pack.edgeLoad e) : 2 * a * w0.edgeLoad e ≤ R.pack.edgeLoad e := by
  have hmul := mul_le_mul_of_nonneg_left (hcap e) (show 0 ≤ 2*a by positivity)
  linarith [R.edge_floor e he]

end NormalizedResidual

/-- R110 §3.2 with the written floors tau_e=sigma/(8D) and
L-floor=(sigma/8)*sqrt(n). All hypotheses are entry data, not multipliers,
factors, a cover certificate, a minimizer, or a promised residual. -/
theorem exists_R110_normalized_residual (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset (Sym2 V)) (w0 : SquareWeight G) {b sigma D : ℝ}
    (hb : 0 < b) (hsigma : 0 < sigma) (hD : 0 < D) (hS : 0 < w0.mass)
    (hcap : ∀ q ∈ allowedSquares G B, w0.weight q ≤ b)
    (h0 : ∀ q ∈ squares G, q ∉ allowedSquares G B → w0.weight q = 0)
    (hpos : ∀ e ∈ G.edgeFinset, 0 < w0.edgeLoad e)
    (hdensity : sigma * densityScale V ≤ w0.mass)
    (hdegree : ∀ x, (G.degree x : ℝ) ≤ D * Real.sqrt (Fintype.card V)) :
    ∃ R : NormalizedResidual G B b w0 (sigma / (8*D))
        ((sigma/8) * Real.sqrt (Fintype.card V)),
      w0.mass / 8 ≤ R.pack.mass ∧
      (sigma/8) * densityScale V ≤ R.pack.mass ∧ 0 < R.pack.mass := by
  have ha : 0 ≤ sigma / (8*D) := by positivity
  have hc : 0 ≤ (sigma/8) * Real.sqrt (Fintype.card V) := by positivity
  obtain ⟨R⟩ := exists_paid_normalized_residual G B w0 hb hcap h0 hpos _ _ ha hc
  have he : (G.edgeFinset.card : ℝ) ≤ D * densityScale V / 2 := by
    have h := physical_edges_le_of_degree G _ hdegree
    dsimp [densityScale]
    nlinarith [h]
  have hmul := mul_le_mul_of_nonneg_left he ha
  have hcalc : sigma/(8*D) * (D * densityScale V / 2) +
      ((sigma/8) * Real.sqrt (Fintype.card V)) * Fintype.card V / 2 =
        sigma * densityScale V / 8 := by
    unfold densityScale
    field_simp
    ring
  have hbill : sigma/(8*D) * G.edgeFinset.card +
      ((sigma/8) * Real.sqrt (Fintype.card V)) * Fintype.card V / 2 ≤ w0.mass / 8 := by
    linarith
  have hmass : w0.mass / 8 ≤ R.pack.mass := by linarith [R.mass_paid]
  refine ⟨R,hmass,?_,lt_of_lt_of_le (by positivity) hmass⟩
  nlinarith [hdensity]

end
end Gibbs713
