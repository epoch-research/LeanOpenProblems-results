import Submission.Round.SwitchExtractCounts

/-!
# First half of switch-table stability

`Detour713.SwitchTable.stability_first_half` extracts a family in the sense of
`SwitchMetric`, for every positive table order. The constant is deliberately
loose. The one discard threshold is `m²` in weighted row costs. It enforces
all three individual cutoffs without floors, even for small `m`.
-/

namespace Detour713.SwitchTable

open Finset PermRound SwitchStability
open scoped Classical
noncomputable section

variable {m : ℕ}

private def rowBudget (T : SwitchTable m) (σ idx : Fin m → Perms m) (i : Fin m) :=
  20*(m*rowHoles T i) + 100*(m*squareErr (σ i)) + 40000*productRow σ idx i

private theorem sum_budget (T : SwitchTable m) (σ idx : Fin m → Perms m)
    (hs : m*(∑ i, squareErr (σ i)) ≤ T.error)
    (hp : (∑ i, productRow σ idx i) ≤ 12*(T.error + m*T.holes)) :
    ∑ i, rowBudget T σ idx i ≤ 500000*(T.error + m*T.holes) := by
  simp only [rowBudget, sum_add_distrib, ← mul_sum, sum_rowHoles]; omega

private theorem budget_cutoffs (T : SwitchTable m) (hm : 0 < m) (σ idx : Fin m → Perms m)
    {i : Fin m} (h : rowBudget T σ idx i ≤ m^2) :
    20*rowHoles T i ≤ m ∧ 100*squareErr (σ i) ≤ m ∧ 40000*productRow σ idx i ≤ m^2 := by
  unfold rowBudget at h
  refine ⟨Nat.le_of_mul_le_mul_left (c := m) ?_ hm, Nat.le_of_mul_le_mul_left (c := m) ?_ hm, by omega⟩
  · rw [Nat.mul_left_comm m 20, ← pow_two]; omega
  · rw [Nat.mul_left_comm m 100, ← pow_two]; omega

/-- Quantitative table-to-family extraction, with no lower bound other than positivity. -/
theorem exists_isFamily_of_cost (T : SwitchTable m) (hm : 0 < m)
    (hc : 200000000*(T.error + m*T.holes) ≤ m^3) : ∃ S : Finset (Perms m), IsFamily S := by
  obtain ⟨a,g,hs,hp⟩ := exists_products T hm
  let σ := normRow T a
  let idx := productIndex σ g
  let w := rowBudget T σ idx
  let R := univ.filter fun i ↦ w i ≤ m^2
  have eqBad : Rᶜ = univ.filter fun i ↦ m^2 < w i := by ext; simp [R]
  have htail : m^2 * Rᶜ.card ≤ 500000*(T.error + m*T.holes) := by
    rw [eqBad]; exact (cost_tail w (m^2)).trans (sum_budget T σ idx hs hp)
  have hR : 400*Rᶜ.card ≤ m := by
    apply Nat.le_of_mul_le_mul_left (c := m^2) _ (Nat.pow_pos hm)
    calc
      m^2*(400*Rᶜ.card) = 400*(m^2*Rᶜ.card) := Nat.mul_left_comm ..
      _ ≤ 400*(500000*(T.error + m*T.holes)) := Nat.mul_le_mul_left _ htail
      _ ≤ m^2*m := by rw [← Nat.mul_assoc, ← pow_succ]; exact hc
  have good {i : Fin m} (hi : i ∈ R) := budget_cutoffs T hm σ idx (mem_filter.mp hi).2
  refine ⟨R.image σ, family_of_retained hm σ idx R hR ?_ (fun _ hi ↦ (good hi).2.1)
    (fun _ hi ↦ (good hi).2.2)⟩
  intro i hi j hj hij
  have sep : m ≤ pd (σ i) (σ j) + rowHoles T i + rowHoles T j := row_separation T a hij
  have h₁ := (good hi).1
  have h₂ := (good hj).1
  omega

/-- The fixed real accuracy can be used directly as `ε` in `nearPeak_tables`. -/
theorem exists_isFamily_of_real_cost (T : SwitchTable m) (hm : 0 < m)
    (hc : (T.error : ℝ) + m*T.holes ≤ (1/200000000 : ℝ)*(m : ℝ)^3) :
    ∃ S : Finset (Perms m), IsFamily S := by
  apply T.exists_isFamily_of_cost hm
  have h : (200000000 : ℝ)*((T.error : ℝ) + m*T.holes) ≤ (m : ℝ)^3 := by linarith only [hc]
  exact_mod_cast h

/-- First half of stability, in absolute-constant form. -/
theorem stability_first_half : ∃ C : ℕ, 0 < C ∧ ∀ m : ℕ, 0 < m → ∀ T : SwitchTable m,
    C*(T.error + m*T.holes) ≤ m^3 → ∃ S : Finset (Perms m), IsFamily S :=
  ⟨200000000, by decide, fun _ hm T ↦ T.exists_isFamily_of_cost hm⟩

end
end Detour713.SwitchTable
