import Submission.Interfaces

/-! Peeling a matrix of path weights on last edges. The two copies of the
vertex set need not be disjoint, and their per-vertex budgets may differ. -/

namespace E571.Heavy
noncomputable section
open Finset SimpleGraph
open scoped Classical

variable {W : Type}

private theorem row_bound (S : Finset W) (adj : W → Prop) (v : W → ℕ) (c : ℕ)
    (hz : ∀ z, ¬ adj z → v z = 0) (hv : ∀ z, v z ≤ c) :
    ∑ z ∈ S, v z ≤ (S.filter adj).card * c := by
  classical
  calc
    _ = ∑ z ∈ S.filter adj, v z := by
      rw [sum_filter]; apply sum_congr rfl; intro z _; split <;> rename_i h
      · rfl
      · exact hz z h
    _ ≤ ∑ _ ∈ S.filter adj, c := sum_le_sum fun z _ => hv z
    _ = _ := by simp

/-- Peeling a low-degree vertex costs at most `M` times its budget. Positive
surplus therefore persists until the required nonempty core is obtained. -/
theorem core_of_mass [Fintype W] (G : SimpleGraph W) (M : ℕ) (v : W → W → ℕ) (row col : W → ℕ)
    (hz : ∀ y z, ¬ G.Adj y z → v y z = 0) (hr : ∀ y z, v y z ≤ row y)
    (hc : ∀ y z, v y z ≤ col z) (A B : Finset W)
    (hs : M * ((∑ y ∈ A, row y) + ∑ z ∈ B, col z) < ∑ y ∈ A, ∑ z ∈ B, v y z) :
    ∃ D : Core G M, D.A ⊆ A ∧ D.B ⊆ B := by
  classical
  have hA : A.Nonempty := by by_contra! he; simp [he] at hs
  have hB : B.Nonempty := by by_contra! he; simp [he] at hs
  by_cases hdA : ∀ y ∈ A, M ≤ (B.filter (G.Adj y ·)).card
  · by_cases hdB : ∀ z ∈ B, M ≤ (A.filter (G.Adj z ·)).card
    · exact ⟨⟨A,B,hA,hB,hdA,hdB⟩,Subset.rfl,Subset.rfl⟩
    · push Not at hdB
      obtain ⟨z,hzB,hsmall⟩ := hdB
      have hcost := (row_bound A (G.Adj z ·) (v · z) (col z)
        (fun y h => hz y z (fun h' => h h'.symm)) (fun y => hc y z)).trans
        (Nat.mul_le_mul_right _ hsmall.le)
      have hbudget := add_sum_erase B col hzB
      have hsplit : (∑ y ∈ A, v y z) + (∑ y ∈ A, ∑ t ∈ B.erase z, v y t) =
          ∑ y ∈ A, ∑ t ∈ B, v y t := by
        rw [← sum_add_distrib]; apply sum_congr rfl; intro y _; exact add_sum_erase B _ hzB
      have hsm : M * ((∑ y ∈ A, row y) + ∑ t ∈ B.erase z, col t) <
          ∑ y ∈ A, ∑ t ∈ B.erase z, v y t := by
        rw [← hsplit, ← hbudget, ← Nat.add_assoc, Nat.mul_add, Nat.mul_add] at hs
        rw [Nat.mul_add]; omega
      obtain ⟨D,ha,hb⟩ := core_of_mass G M v row col hz hr hc A (B.erase z) hsm
      exact ⟨D,ha,hb.trans (erase_subset ..)⟩
  · push Not at hdA
    obtain ⟨y,hyA,hsmall⟩ := hdA
    have hcost := (row_bound B (G.Adj y ·) (v y) (row y) (hz y) (hr y)).trans
      (Nat.mul_le_mul_right _ hsmall.le)
    have hbudget := add_sum_erase A row hyA
    have hsplit := add_sum_erase A (fun t => ∑ z ∈ B, v t z) hyA
    have hsm : M * ((∑ t ∈ A.erase y, row t) + ∑ z ∈ B, col z) <
        ∑ t ∈ A.erase y, ∑ z ∈ B, v t z := by
      rw [← hsplit, ← hbudget, Nat.add_assoc, Nat.mul_add] at hs
      omega
    obtain ⟨D,ha,hb⟩ := core_of_mass G M v row col hz hr hc (A.erase y) B hsm
    exact ⟨D,ha.trans (erase_subset ..),hb⟩
termination_by A.card + B.card
decreasing_by all_goals first | exact Nat.add_lt_add_left (card_erase_lt_of_mem (by assumption)) _ | exact Nat.add_lt_add_right (card_erase_lt_of_mem (by assumption)) _

end
end E571.Heavy
