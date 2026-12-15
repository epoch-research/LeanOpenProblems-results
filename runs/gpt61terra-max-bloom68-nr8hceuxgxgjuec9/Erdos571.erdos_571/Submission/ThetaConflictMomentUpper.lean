import Submission.ConflictWalkLogConvex
import Submission.ConflictWalkLower
import Submission.CompleteBipartiteUpper

/-!
# Locally conflict-robust theta bounds from walk moments

The bad-cycle estimate and log-convexity imply a polynomial relation among
minimum degree, maximum degree, and order of a theta-free graph.  In
particular, for any fixed almost-regularity factor this gives the sharp
`1+1/k` exponent for *all* theta lengths and branch counts, with
simultaneously locally bounded vertex and edge conflicts.  No global
conflict-class bound is used.  This theorem concerns almost-regular hosts;
a general-host regularization theorem is not assumed.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace E571ThetaConflictMoment

open E571ConflictWalkAverage E571EdgeConflict E571VertexEdgeConflict E571ThetaFamily

/-- The explicit multiplier in the final paired-walk ratio bound. -/
def momentFactor (k p qV qE : ℕ) : ℕ := (p-1)^2 * badCycleBudget k qV qE

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)

/-- A jointly theta-free graph has at most `n*(C*D)^k` homomorphic
`2k`-cycles, where `D` is its maximum-degree bound and `C` is explicit. -/
theorem pairedWalks_le_card_mul_degree_pow
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE) (qV qE D k : ℕ) (hk : 2 ≤ k)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hmax : ∀ v, G.degree v ≤ D) (p : ℕ) (hp : 2 ≤ p)
    (hfree : ¬ JointCleanCopy G RV RE (theta k hk p)) :
    totalPairedWalks G k ≤ Fintype.card V * (momentFactor k p qV qE * D)^k := by
  apply totalPairedWalks_le_card_mul_pow G k (momentFactor k p qV qE * D) (by omega)
  exact pairedWalks_le_of_joint_theta_free G RV RE hsymV hsymE qV qE D k hk hV hE hmax p hp hfree

/-- In a nonempty jointly theta-free host, minimum and maximum degrees
satisfy the explicit polynomial constraint below. -/
theorem minDegree_power_le [Nonempty V]
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE) (qV qE D d k : ℕ) (hk : 2 ≤ k)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hmax : ∀ v, G.degree v ≤ D) (hmin : ∀ v, d ≤ G.degree v)
    (p : ℕ) (hp : 2 ≤ p) (hfree : ¬ JointCleanCopy G RV RE (theta k hk p)) :
    d^(2*k) ≤ Fintype.card V * (momentFactor k p qV qE * D)^k :=
  (minDegree_pow_le_totalPairedWalks G k d hmin).trans
    (pairedWalks_le_card_mul_degree_pow G RV RE hsymV hsymE qV qE D k hk hV hE hmax p hp hfree)

/-- Under a `K`-almost-regular degree comparison, the minimum degree has
the sharp `n^(1/k)` order. -/
theorem almostRegular_minDegree_pow_le [Nonempty V]
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE) (qV qE K d k : ℕ) (hk : 2 ≤ k)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hmax : ∀ v, G.degree v ≤ K*d) (hmin : ∀ v, d ≤ G.degree v)
    (p : ℕ) (hp : 2 ≤ p) (hfree : ¬ JointCleanCopy G RV RE (theta k hk p)) :
    d^k ≤ Fintype.card V * (momentFactor k p qV qE * K)^k := by
  by_cases hz : d = 0
  · simp [hz, show k ≠ 0 by omega]
  · have hpos : 0 < d^k := Nat.pow_pos (Nat.pos_of_ne_zero hz)
    have h := minDegree_power_le G RV RE hsymV hsymE qV qE (K*d) d k hk hV hE hmax hmin p hp hfree
    have hc : d^k * d^k ≤ (Fintype.card V * (momentFactor k p qV qE * K)^k) * d^k := by
      calc
        d^k * d^k = d^(2*k) := by rw [← pow_add]; congr 1 <;> omega
        _ ≤ Fintype.card V * (momentFactor k p qV qE * (K*d))^k := h
        _ = (Fintype.card V * (momentFactor k p qV qE * K)^k) * d^k := by
          rw [show momentFactor k p qV qE * (K*d) = (momentFactor k p qV qE * K)*d by ring,
            mul_pow]
          ring
    exact Nat.le_of_mul_le_mul_right hc hpos

/-- The explicit integral edge constant for the almost-regular result. -/
def almostRegularEdgeConstant (k p qV qE K : ℕ) : ℕ :=
  (K * (momentFactor k p qV qE * K))^k

/-- Sharp-exponent integral edge bound for every almost-regular host.  The
parameter `K` bounds the ratio of maximum degree to the displayed minimum
degree `d`; local conflicts are otherwise arbitrary. -/
theorem almostRegular_edges_power_le
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE) (qV qE K d k : ℕ) (hk : 2 ≤ k)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hmax : ∀ v, G.degree v ≤ K*d) (hmin : ∀ v, d ≤ G.degree v)
    (p : ℕ) (hp : 2 ≤ p) (hfree : ¬ JointCleanCopy G RV RE (theta k hk p)) :
    G.edgeFinset.card^k ≤ almostRegularEdgeConstant k p qV qE K * (Fintype.card V)^(k+1) := by
  classical
  have hsum : (∑ v : V, G.degree v) ≤ Fintype.card V * (K*d) := by
    calc
      _ ≤ ∑ _v : V, K*d := Finset.sum_le_sum (fun v _ => hmax v)
      _ = Fintype.card V * (K*d) := by simp
  rw [G.sum_degrees_eq_twice_card_edges] at hsum
  have hedges : G.edgeFinset.card ≤ Fintype.card V * (K*d) := by omega
  by_cases hn : Fintype.card V = 0
  · have hzero : Fintype.card V * (K*d) = 0 := by rw [hn]; simp
    have he : G.edgeFinset.card = 0 := Nat.eq_zero_of_le_zero (hedges.trans hzero.le)
    simp [he, show k ≠ 0 by omega]
  · letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hd := almostRegular_minDegree_pow_le G RV RE hsymV hsymE qV qE K d k hk
      hV hE hmax hmin p hp hfree
    calc
      G.edgeFinset.card^k ≤ (Fintype.card V * (K*d))^k := Nat.pow_le_pow_left hedges k
      _ = (Fintype.card V)^k * K^k * d^k := by simp only [mul_pow]; ring
      _ ≤ (Fintype.card V)^k * K^k *
          (Fintype.card V * (momentFactor k p qV qE * K)^k) := Nat.mul_le_mul_left _ hd
      _ = almostRegularEdgeConstant k p qV qE K * (Fintype.card V)^(k+1) := by
        unfold almostRegularEdgeConstant
        rw [mul_pow, pow_succ]
        ring

/-- Real-power sharp exponent for jointly conflict-free theta avoidance in
every fixed-almost-regular host. -/
theorem almostRegular_edges_le_rpow
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE) (qV qE K d k : ℕ) (hk : 2 ≤ k)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hmax : ∀ v, G.degree v ≤ K*d) (hmin : ∀ v, d ≤ G.degree v)
    (p : ℕ) (hp : 2 ≤ p) (hfree : ¬ JointCleanCopy G RV RE (theta k hk p)) :
    (G.edgeFinset.card : ℝ) ≤ (almostRegularEdgeConstant k p qV qE K : ℕ) *
      (Fintype.card V : ℝ)^(1+1/(k : ℝ)) := by
  have h := E571CompleteBipartiteUpper.le_rpow_of_integral_power_bound
    G.edgeFinset.card (Fintype.card V) k (k+1) (almostRegularEdgeConstant k p qV qE K)
    (by omega) (almostRegular_edges_power_le G RV RE hsymV hsymE qV qE K d k hk
      hV hE hmax hmin p hp hfree)
  simpa only [E571ThetaFamily.integral_exponent k hk] using h

end E571ThetaConflictMoment
