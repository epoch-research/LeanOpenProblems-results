import Submission.Proof.LedgerAccounting
import Submission.Proof.LedgerSquares

/-!
# Source-independent actual mixed component ledger

Finite graphs on one original carrier; T is any subgraph of G. The endpoint
uses exactly `ModelAudit.X`, `MixedCoverage.Wstar`, and `InactiveGrid.L`.
No source-freeness, mesocap, degree floor, model, or selection oracle is assumed.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Finset ActualContext MixedCoverage
open scoped BigOperators Classical
namespace ActualLedger
noncomputable section
variable {V : Type*} [Fintype V]

/-- The actual finite component ledger, with ALL physical roots. The
inactive graph is the literal edge difference G\\T, and L counts physical
square keys with BOTH diagonals outside the same B. -/
theorem X_ledger (T G B : SimpleGraph V) (hTG : T ≤ G)
    (hcl : ActualContext.LocallyClustered G B) (h9 : SquareCore.LocalNine G B) :
    ModelAudit.X G B ≤ 2 * MixedCoverage.Wstar T G B +
      4 * InactiveGrid.L (G \ T) B + 18 * G.edgeFinset.card := by
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let : DecidableEq V := Classical.decEq V
  have hp (u v : V) :
      (if u ≠ v then k G B u v - 1 else 0) ≤
        (if u ≠ v then rstar T G B u v else 0) +
        (if u ≠ v then rstar T G B v u else 0) +
        (if u ≠ v ∧ ¬ B.Adj u v then m (G \ T) B u v else 0) +
        (if B.Adj u v then codeg G u v else 0) := by
    by_cases huv : u = v
    · subst v
      simp
    · by_cases hb : B.Adj u v
      · have hk := k_le_codeg G B hcl u v
        simp only [ne_eq,huv,not_false_eq_true,if_true,hb,not_true_eq_false,and_false,if_false,add_zero]
        omega
      · simpa [huv,hb] using local_ledger T G B hTG hcl h9 u v
  calc
    ModelAudit.X G B ≤ ∑ u : V, ∑ v : V,
        ((if u ≠ v then rstar T G B u v else 0) +
        (if u ≠ v then rstar T G B v u else 0) +
        (if u ≠ v ∧ ¬ B.Adj u v then m (G \ T) B u v else 0) +
        (if B.Adj u v then codeg G u v else 0)) :=
      sum_le_sum (fun u _ => sum_le_sum (fun v _ => hp u v))
    _ = Wstar T G B + Wstar T G B + 4 * InactiveGrid.L (G \ T) B + orderedHCharge G B := by
      simp only [sum_add_distrib]
      rw [← Wstar_eq_ordered,ordered_reverse_rows,ordered_inactive_Fubini]
      rfl
    _ ≤ 2 * Wstar T G B + 4 * InactiveGrid.L (G \ T) B + 18 * G.edgeFinset.card := by
      have hb := orderedBCharge_le G B h9
      omega

/-- Real-cast form with the same three exact natural statistics. -/
theorem X_ledger_real (T G B : SimpleGraph V) (hTG : T ≤ G)
    (hcl : ActualContext.LocallyClustered G B) (h9 : SquareCore.LocalNine G B) :
    (ModelAudit.X G B : ℝ) ≤ 2 * (MixedCoverage.Wstar T G B : ℝ) +
      4 * (InactiveGrid.L (G \ T) B : ℝ) + 18 * (G.edgeFinset.card : ℝ) := by
  exact_mod_cast X_ledger T G B hTG hcl h9

/-- The one-Q corollary reuses the canonical R139 actual-context budget;
its two extra edge units are the diagonal outer-pair charge. -/
theorem Q_ledger (T G B : SimpleGraph V) (hTG : T ≤ G)
    (hcl : ActualContext.LocallyClustered G B) (h9 : SquareCore.LocalNine G B) :
    ActualContext.Q G B ≤ Fintype.card V * (Fintype.card V - 1) +
      2 * MixedCoverage.Wstar T G B + 4 * InactiveGrid.L (G \ T) B + 20 * G.edgeFinset.card := by
  have hx := X_ledger T G B hTG hcl h9
  have hq := ModelAudit.Q_budget_X G B hcl
  omega

/-- Real one-Q budget, retaining the exact correction n(n-1). -/
theorem Q_ledger_real (T G B : SimpleGraph V) (hTG : T ≤ G)
    (hcl : ActualContext.LocallyClustered G B) (h9 : SquareCore.LocalNine G B) :
    (ActualContext.Q G B : ℝ) ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) +
      2 * (MixedCoverage.Wstar T G B : ℝ) + 4 * (InactiveGrid.L (G \ T) B : ℝ) +
      20 * (G.edgeFinset.card : ℝ) := by
  have hx := X_ledger_real T G B hTG hcl h9
  have hq := ModelAudit.Q_budget_X_real G B hcl
  linarith

end
end ActualLedger
