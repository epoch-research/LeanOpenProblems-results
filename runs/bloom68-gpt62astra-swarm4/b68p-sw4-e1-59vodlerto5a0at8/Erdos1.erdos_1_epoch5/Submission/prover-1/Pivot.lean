import Submission.PumpGate
import Submission.PumpLimit
/-! A sequence of cube-admissible rational bases with small determinant / column-sum ratio. -/
namespace Pivot

theorem exists_matrix (e : ℝ) (he : 0 < e) :
    ∃ (n : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) (s : ℚ),
      (0<s ∧ 0<A.det ∧ (A.det:ℝ)/(s:ℝ)<e) ∧ (∀ j, ∑ i, A i j = s) ∧
      (∀ z : Fin (n+1) → ℤ, (∀ i, |(A.mulVec (fun j => (z j : ℚ))) i|<1) → z=0) := by
  let P : PumpPredicate := fun _ _ _ A g => Gate A g ∧ Cube A
  apply exists_matrix_of_pump P ⟨gate_one,cube_one⟩ _ _ e he
  · intro ι _ _ m _ _ ho A g h
    exact ⟨pump_gate ho h.1, pump_cube ho h.1 h.2⟩
  · intro ι _ _ A g h
    exact h.2

end Pivot
#print axioms Pivot.exists_matrix
