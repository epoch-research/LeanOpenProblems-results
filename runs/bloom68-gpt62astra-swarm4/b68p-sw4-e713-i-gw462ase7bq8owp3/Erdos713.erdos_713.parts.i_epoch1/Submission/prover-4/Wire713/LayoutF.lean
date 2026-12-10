import Submission.Wire713.Diagram
import Submission.Wire713.Mid.PlaneChart

/-! # The folded layout of the two-tail graph

The pattern has two line roles for each tail of `Mid713.F`. All other roles
have distinct labels. Thus even counting both shores together, a label is
used at most twice.
-/

namespace Wire713

open Finset SimpleGraph

private def g : Role → Fin 7 ⊕ Fin 8 :=
  Sum.map ![0, 1, 3, 6, 2, 4, 5] ![0, 1, 2, 3, 4, 5, 6, 6, 7, 7]

private theorem g_inc : ∀ i j, flag i j → Mid713.F.Adj (g (.inl i)) (g (.inr j)) := by
  decide

private theorem g_cap : ∀ q, (univ.filter (fun a ↦ g a = q)).card ≤ 2 := by decide

/-- Postcomposing the role labels with a copy of `F` gives a layout in any host. -/
theorem layout_of_F {I : Type*} {J : SimpleGraph I} (hf : Mid713.F ⊑ J) :
    Nonempty (Layout J) := by
  classical
  obtain ⟨f⟩ := hf
  refine ⟨⟨fun a ↦ f (g a), fun i j h ↦ f.toHom.map_rel (g_inc i j h), ?_⟩⟩
  intro z
  by_cases hz : ∃ q, f q = z
  · obtain ⟨q, rfl⟩ := hz
    refine (card_le_card ?_).trans ((g_cap q).trans (by decide : 2 ≤ 3))
    exact fun a ha ↦ mem_filter.mpr ⟨mem_univ _, f.injective (mem_filter.mp ha).2⟩
  · rw [filter_false_of_mem (fun a _ h ↦ hz ⟨g a, h⟩), card_empty]
    decide

end Wire713
