import FormalConjecturesUtil
/-! # Finite measures and rational lines for sparse cofactor reconstruction -/


namespace Sec8

noncomputable def mass {ι : Type*} (S : Finset ι) (w : ι → ℝ) (P : ι → Prop) : ℝ := by
  classical
  exact ∑ s ∈ S, if P s then w s else 0

abbrev Line := ℚ × ℚ

def OnLine (y : ℕ → ℤ) (l : Line) (d : ℕ) : Prop := (y d : ℚ) = l.1 + l.2 * (d : ℚ)

end Sec8
