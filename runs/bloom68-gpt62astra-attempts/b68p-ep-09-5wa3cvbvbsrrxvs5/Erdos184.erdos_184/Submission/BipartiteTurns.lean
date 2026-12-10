import Submission.TurnCycles
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! ## Two-step descents on a two-colored cycle -/
namespace SortedTurn.Cycle
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] {G : SimpleGraph V} (C : SortedTurn.Cycle G)

/-- The two-step permutation preserves each color class. Take a maximal label
in each: these give two distinct descending turns. -/
theorem two_le_of_colors (f : C.Index → Fin 2) (hf : ∀ j, f j ≠ f (j+1)) : 2 ≤ C.descents := by
  classical
  have hjump (j) : f (j+1+1) = f j := by have := hf j; have := hf (j+1); omega
  have hdes (j : C.Index) : ∃ a, f a = f j ∧ C.vertex (a+1+1) < C.vertex a := by
    let s := univ.filter fun i ↦ f i = f j
    have hs : s.Nonempty := ⟨j, by simp [s]⟩
    obtain ⟨a,ha,hd⟩ := C.exists_descent hs (by intro i; simp [s, hjump])
    exact ⟨a, (mem_filter.mp ha).2, hd⟩
  obtain ⟨a,ha,hda⟩ := hdes 0
  obtain ⟨b,hb,hdb⟩ := hdes (0+1)
  rw [C.descents_eq_card]
  exact one_lt_card.mpr ⟨a, by simpa using hda, b, by simpa using hdb,
    fun h ↦ hf 0 (ha.symm.trans ((congrArg f h).trans hb))⟩

theorem two_le_of_bipartite (hb : G.IsBipartite) : 2 ≤ C.descents := by
  obtain ⟨c⟩ := hb
  exact C.two_le_of_colors (fun j ↦ c (C.vertex j)) (fun j ↦ c.valid (C.step j))

end SortedTurn.Cycle
