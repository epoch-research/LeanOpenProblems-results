import FormalConjecturesUtil

/-! # Choosing the heavy-path thresholds by length -/
namespace Erdos571.HeavyPivot

theorem exists_controls (B : (ℕ → ℕ) → ℕ → ℕ) (F : ℕ → ℕ → ℕ)
    (C h k : ℕ) (hz : ∀ M, B M 0 = 1)
    (hs : ∀ M j, B M (j+1) = (j+2)*(M (j+1)+1)*(B M j)^2) :
    ∃ (M : ℕ → ℕ) (D₀ : ℕ),
      (∀ j, 0 < B M j) ∧ (∀ j, 0 < j → M j = F j (B M (j-1))) ∧
      ∀ j ≤ k, 4*(C*(B M (j-1)))*(h+1) ≤ D₀ := by
  classical
  let b : ℕ → ℕ := Nat.rec 1 (fun j z ↦ (j+2)*(F (j+1) z+1)*z^2)
  let M (j : ℕ) := F j (b (j-1))
  have hMb (j : ℕ) : B M j = b j := by
    induction j with
    | zero => exact hz M
    | succ j ih => rw [hs, ih]; rfl
  have hbpos (j : ℕ) : 0 < b j := by
    induction j with
    | zero => exact Nat.zero_lt_one
    | succ j ih => change 0 < (j+2)*(F (j+1) (b j)+1)*(b j)^2; positivity
  let d (j : ℕ) := 4*(C*B M (j-1))*(h+1)
  refine ⟨M, (Finset.range (k+1)).sup d, fun j ↦ (hMb j) ▸ hbpos j, ?_, ?_⟩
  · intro j _; rw [hMb]
  · intro j hj; exact Finset.le_sup (f := d) (Finset.mem_range.mpr (by omega))

end Erdos571.HeavyPivot
