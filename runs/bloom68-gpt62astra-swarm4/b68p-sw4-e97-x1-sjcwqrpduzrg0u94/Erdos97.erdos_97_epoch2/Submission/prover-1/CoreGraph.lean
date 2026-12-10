import Submission.CoreEdges

/-! # The four certified neighbors as a finite set of polygon indices -/

namespace E97Core

theorem point_neighbors (z : Row → ℝ) (hbar : ∀ e, barF z e = 0) (p : Idx) :
    ∃ T : Finset Idx, T.card = 4 ∧ ∀ q ∈ T, dist (point z p) (point z q) = 1 := by
  classical
  obtain ⟨f, hf, hdist⟩ := core_neighbors z hbar p
  let g : Fin 4 ↪ Idx := ⟨f, hf⟩
  refine ⟨Finset.univ.map g, by simp, ?_⟩
  intro q hq
  obtain ⟨t, -, rfl⟩ := Finset.mem_map.mp hq
  exact hdist t

end E97Core
