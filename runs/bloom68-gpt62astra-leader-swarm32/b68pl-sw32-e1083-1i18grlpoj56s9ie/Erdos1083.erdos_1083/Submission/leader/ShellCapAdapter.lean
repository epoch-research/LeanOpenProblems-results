import Submission.DimensionCap
import Submission.ShellBudget

/-! The lower-dimensional spherical induction hypotheses supply the shell budget. -/

namespace Erdos1083.ShellCapAdapter

/-- `SphereCap` is indexed by ambient rank, so rank two uses the unit circle bound. -/
theorem unit_circle_cap (s : ℕ) : SphereSlice.SphereCap 2 s (2 * (s + 1)) := by
  intro Q hQ hs
  calc
    Q.card ≤ (distinctDistances Q + 1) * 2 := DistanceSlice.unit_circle_mass Q hQ
    _ ≤ (s + 1) * 2 := Nat.mul_le_mul_right 2 (Nat.add_le_add_right hs 1)
    _ = 2 * (s + 1) := Nat.mul_comm ..

/-- A single threshold constant works for every cloud size and palette size at this slack. -/
theorem exists_budget {d : ℕ} (hd : 4 ≤ d)
    (ih : ∀ j : ℕ, 2 ≤ j → j < d → DimensionCap.Spherical j) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n s : ℕ,
      K * ((s : ℝ) + 1) ^ ((d : ℝ) / 2 + ε) < n → ShellChart.Budget d n s :=
  ShellBudget.exists_budget hd hε.le (fun j hj hdj => ih j hj hdj ε hε) unit_circle_cap

end Erdos1083.ShellCapAdapter
