import Submission.EPSD
/-! Bounding the off-diagonal p-adic energy by a real height cap. -/
namespace E126

theorem sum_W_ge_real {B : Finset ℕ} {p : ℕ} {H : ℝ}
    (hp : p.Prime) (hB : ∀ b ∈ B, 0 < b)
    (hbound : ∀ a∈B, ∀ b∈B, a ≠ b → (wp p a b:ℝ) * L p ≤ H ∧ (wm p a b:ℝ) * L p ≤ H)
    (hH : 0 ≤ H) : - (B.card : ℝ) * H ≤ ∑ z ∈ B.offDiag, W p z.1 z.2 := by
  have hL : 0 < L p := Real.log_pos (by exact_mod_cast hp.one_lt)
  let M := ⌊H / L p⌋₊
  have hML : (M : ℝ) * L p ≤ H :=
    (le_div_iff₀ hL).mp (Nat.floor_le (div_nonneg hH hL.le))
  have hm : ∀ a∈B, ∀ b∈B, a ≠ b → wp p a b ≤ M ∧ wm p a b ≤ M := by
    intro a ha b hb hab
    obtain ⟨h₁, h₂⟩ := hbound a ha b hb hab
    exact ⟨Nat.le_floor ((le_div_iff₀ hL).mpr h₁), Nat.le_floor ((le_div_iff₀ hL).mpr h₂)⟩
  calc
    - (B.card : ℝ) * H ≤ - (B.card : ℝ) * ((M : ℝ) * L p) :=
      mul_le_mul_of_nonpos_left hML (neg_nonpos.mpr (Nat.cast_nonneg _))
    _ = - (B.card : ℝ) * M * L p := (mul_assoc _ _ _).symm
    _ ≤ _ := sum_W_ge B hp hB hm

end E126
