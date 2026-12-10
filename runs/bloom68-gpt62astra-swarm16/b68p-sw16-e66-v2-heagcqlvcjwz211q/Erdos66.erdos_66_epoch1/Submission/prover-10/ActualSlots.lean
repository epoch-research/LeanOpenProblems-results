import Submission.SlotWindow
import Submission.SlotHue

/-! # Existence of the prime-slot input for the mixed radix schedule -/

namespace Erdos66.ActualSlots

open Filter

/-- The characteristic-zero lift supplies the required hue law for each fixed choice of signs. -/
theorem hueLaw {K m : ℕ} (hK : 0 < K) (hm : 0 < m)
    (σ : Fin K → ℤ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) : SlotWindow.HueLaw K m σ := by
  obtain ⟨C,p₀,h⟩ := SlotHue.exists_hue_pow m hK hm σ hσ
  refine ⟨C,p₀,?_⟩
  intro p _ hp hlabel _ hη hs
  obtain ⟨N,hue,hN,hb⟩ := h p hp hlabel hη hs
  refine ⟨Moment.blockCount m,N,hue,Moment.cube_le_blockCount m,hN,?_⟩
  exact MakeScalarSlot.CollisionBound.of_nat hb (by push_cast; linarith)

/-- At every sufficiently large logarithmic scale there is a radix carrying all
representation, pinning, multiplicity, marked-row and entropy guarantees at this rank. -/
theorem goodWindow (k : ℕ) : ∀ᶠ X : ℝ in atTop, ∃ b : ℕ,
    1 < b ∧ SlotCertificate.Good k b ∧ X ≤ Real.log b ∧ Real.log b ≤ 64 * X :=
  SlotWindow.eventually_of_hueLaw k (hueLaw (RankBudget.K_pos k) (RankBudget.m_pos k))

end Erdos66.ActualSlots
