import Submission.CycleGlueBridge
import Submission.LatticeIter
/-! Unconditional small determinant cube-admissible root slices. -/
namespace Erdos1.LatticeGlue
open OddCycleGadget Matrix

theorem oddCycleGadgets : Gadgets := by
  intro m
  obtain ⟨k,hk⟩ := exists_width m
  refine ⟨2*k+2, cyc (2*k+3) (1/2), cycle_cubeFree k, cycle_onePort k, ?_, ?_, ?_⟩
  · intro j; rw [cyc_colsum]; norm_num
  · rw [det_cyc_odd]; positivity
  · rwa [det_cyc_odd]

theorem arbitrarily_small_slices (ε : ℝ) (he : 0 < ε) :
    ∃ (d : ℕ) (T : Matrix (Fin (d+1)) (Fin d) ℚ), 1 ≤ d ∧
      (∀ j, ∑ i, T i j = 0) ∧ 0 < |(T.submatrix Fin.castSucc id).det| ∧
      ((|(T.submatrix Fin.castSucc id).det| : ℚ) : ℝ) ≤ ε ∧
      (∀ z : Fin d → ℤ, z ≠ 0 → ∃ i, 1 ≤ |(T *ᵥ fun j => (z j : ℚ)) i|) :=
  small_basis oddCycleGadgets ε he

end Erdos1.LatticeGlue
