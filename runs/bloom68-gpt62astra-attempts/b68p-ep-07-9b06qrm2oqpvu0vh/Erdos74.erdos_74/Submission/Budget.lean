import Submission.Certificate
import Submission.Balls
import Submission.Layers

/-! A diverging budget which enforces the deletion bound of each scale on its certificates. -/

namespace E74Proof

open Filter SimpleGraph

private def cutoff (i : ℕ) : ℕ := certSize (scale i) i + i

private theorem cutoff_covers (n : ℕ) : ∃ i, n ≤ cutoff i :=
  ⟨n, Nat.le_add_left ..⟩

/-- Least stage whose cutoff includes the given size. -/
noncomputable def budget (n : ℕ) : ℕ := Nat.find (cutoff_covers n)

theorem budget_tendsto : Tendsto budget atTop atTop := by
  apply tendsto_atTop.2
  intro b
  refine eventually_atTop.2 ⟨(Finset.range b).sup cutoff + 1, ?_⟩
  intro n hn
  by_contra! hb
  have h := Finset.le_sup (f := cutoff) (Finset.mem_range.mpr hb)
  have h' : n ≤ cutoff (budget n) := Nat.find_spec (cutoff_covers n)
  omega

private theorem budget_le {n i : ℕ} (h : n ≤ certSize (scale i) i) : budget n ≤ i :=
  Nat.find_min' (cutoff_covers n) (h.trans (Nat.le_add_right ..))

/-- Every graph meeting this budget on its finite vertex sets is four-colorable. -/
theorem colorable_of_budget {V : Type*} (G : SimpleGraph V)
    (h : ∀ s : Finset V, LocalDel G s (budget s.card)) : G.Colorable 4 := by
  apply colorable_of_scales G balls_bicol
  intro i
  apply shortEven_of_local G (scale i) i
  intro s hs
  obtain ⟨D, hD, hc⟩ := h s
  exact ⟨D, hD.trans (budget_le hs), hc⟩

end E74Proof
