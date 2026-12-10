import Submission.Proof.CoreDyadic

/-! Positive terminal ACTUAL-square cores under a proved finite numerical
bin guard. This does not assert source forcing. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace SquareCore
open Finset SimpleGraph Balance713
open scoped Classical
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

def alpha : ℝ := 1/64
def forbiddenBudget : ℕ := 600

theorem alpha_pos : 0 < alpha := by norm_num [alpha]

namespace NumericalTerminal
variable {G : SimpleGraph V} {w : SquareWeight G} {α : ℝ} {A : Finset (SquareKey V)}

theorem pair_floor (h : NumericalTerminal w α A) {p : Sym2 V} (hp : 0 < (w.restrict A).demand p) :
    α * w.demand p < (w.restrict A).demand p := by
  simpa only [nodeMass_pair] using h (Node.pair p) (by simpa only [nodeMass_pair] using hp)

theorem triple_floor (h : NumericalTerminal w α A) {p : Sym2 V} {u : V} (hp : 0 < (w.restrict A).q p u) :
    α * w.q p u < (w.restrict A).q p u := by
  simpa only [nodeMass_triple] using h (Node.triple (p,u)) (by simpa only [nodeMass_triple] using hp)

theorem edge_floor (h : NumericalTerminal w α A) {e : Sym2 V} (he : 0 < (w.restrict A).edgeLoad e) :
    α * w.edgeLoad e < (w.restrict A).edgeLoad e := by
  simpa only [nodeMass_edge] using h (Node.edge e) (by simpa only [nodeMass_edge] using he)

theorem vertex_floor (h : NumericalTerminal w α A) {x : V} (hx : 0 < (w.restrict A).vertexLoad x) :
    α * w.vertexLoad x < (w.restrict A).vertexLoad x := by
  have hh := h (Node.vertex x) (by rw [nodeMass_vertex]; positivity)
  rw [nodeMass_vertex,nodeMass_vertex] at hh
  linarith
end NumericalTerminal

/-- All original root coordinates remain in the fund's domain; q/2 is zero
where the actual current demand is zero. -/
theorem masked_funds {G : SimpleGraph V} (w : SquareWeight G) (A : Finset (SquareKey V))
    (oldActivity : Sym2 V → ℝ) (ha : ∀ e, 2*w.edgeLoad e ≤ oldActivity e) :
    (∀ r, (w.restrict A).balanced r ≤ w.balanced r) ∧
    (∀ e, fundLoad G (w.restrict A).balanced e = (w.restrict A).edgeLoad e) ∧
    (∀ e, activity (w.restrict A) (w.restrict A).balanced e ≤ oldActivity e) := by
  refine ⟨?_,fun e => (w.restrict A).balanced_load e,?_⟩
  · intro r
    exact div_le_div_of_nonneg_right (w.q_mono (w.restrict_le A) _ _) (by norm_num)
  · intro e
    rw [SquareWeight.balanced_activity]
    exact (mul_le_mul_of_nonneg_left (w.edgeLoad_mono (w.restrict_le A) e) (by norm_num)).trans (ha e)

/-- Numerical finite endpoint. The only loss guard is the explicit `finiteG`
expression, whose geometric-bill domination is a kernel theorem, not a premise.
The mask, original carrier (including isolates), factors, B and activity stay fixed. -/
theorem closed_core_finite {G B : SimpleGraph V} {w : SquareWeight G} {t : Sym2 V → ℝ}
    {D k σ θ d R H : ℝ} {a0 : Sym2 V → ℝ}
    (I : Input G B w t D k σ θ d a0) (hR : 320 ≤ R)
    (J : ℕ) (hcover : H ≤ dyadic R J)
    (hmid : midError w B t R H ≤ w.mass/8)
    (hguard : finiteG V D k σ R J forbiddenBudget ≤ 1/8) :
    ∃ A : Finset (SquareKey V), A ⊆ midMask G B t R H ∧
      (17/32:ℝ)*w.mass ≤ (w.restrict A).mass ∧ 0 < (w.restrict A).mass ∧
      NumericalTerminal w alpha A ∧ Robust (w.restrict A) B forbiddenBudget ∧
      (∀ e, activity (w.restrict A) (w.restrict A).balanced e ≤ a0 e) := by
  obtain ⟨A,L,run,term,rob⟩ := exists_run w B alpha forbiddenBudget
    (midMask G B t R H) (midMask_subset G B t R H)
  have hgeo := run.geometric_bill_eighth I hR J hcover hguard
  have hledger := run.ledger_fourteen (midMask_subset G B t R H) alpha_pos.le
  have hinit := mid_initial_mass w B t R H
  have hmass : (w.restrict A).mass = maskMass w A :=
    (w.restrict_mass A (run.subset.trans (midMask_subset G B t R H)))
  have hretain : (17/32:ℝ)*w.mass ≤ (w.restrict A).mass := by
    rw [hmass]
    rw [hinit] at hledger
    norm_num only [alpha] at hledger
    linarith
  refine ⟨A,run.subset,hretain,(mul_pos (by norm_num) I.mass_pos).trans_le hretain,term,rob,?_⟩
  exact (masked_funds w A a0 (fun e => (I.activity e).1)).2.2

end
end SquareCore
