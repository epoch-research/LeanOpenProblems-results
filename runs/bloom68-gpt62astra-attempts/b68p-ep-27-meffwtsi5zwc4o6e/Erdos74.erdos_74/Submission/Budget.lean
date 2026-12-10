import Submission.Witness
import Submission.Few
import Submission.Layers

/-! A slowly growing budget for which every graph satisfying the deletion bounds
is four-colorable. -/

namespace E74

open Filter

private def cutoff (i : ℕ) := i + witnessSize (radius i) i

private theorem cutoff_exists (n : ℕ) : ∃ i, n ≤ cutoff i := ⟨n, Nat.le_add_right _ _⟩

/-- The first stage whose test size covers `n`. -/
noncomputable def budget (n : ℕ) : ℕ := Nat.find (cutoff_exists n)

/-- Each fixed finite initial segment of stages covers only boundedly many sizes. -/
theorem budget_diverges : Tendsto budget atTop atTop := by
  apply tendsto_atTop_atTop.2
  intro k
  let N := (Finset.range k).sup cutoff
  refine ⟨N+1, fun n hn ↦ ?_⟩
  by_contra! h
  have hs : n ≤ cutoff (budget n) := Nat.find_spec (cutoff_exists n)
  have hu : cutoff (budget n) ≤ N := Finset.le_sup (f := cutoff) (Finset.mem_range.mpr h)
  omega

theorem four_of_budget {V : Type*} (G : SimpleGraph V)
    (h : ∀ s : Finset V, ∃ D : Finset (Sym2 V), D.card ≤ budget s.card ∧
      TwoOn (G.deleteEdges (D : Set (Sym2 V))) (s : Set V)) : G.Colorable 4 := by
  apply four_of_repairs G few
  intro i
  apply repairs
  intro s hs
  obtain ⟨D, hD, hc⟩ := h s
  have hb : budget s.card ≤ i := Nat.find_min' (cutoff_exists _) (hs.trans (Nat.le_add_left _ _))
  exact ⟨D, hD.trans hb, hc⟩

end E74
