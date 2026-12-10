import Submission.CollisionCurvature104
import Submission.ESRealization104

/-! # Curvature in the actual rank-three collision model -/

namespace Erdos104.ESCapture.Generic
open IntermediateField Erdos104.CollisionCurvature

variable {k E L : Type*} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
  [IsScalarTower k E L] [CharZero L]
  {u : Slot → L} {q : Fin 2 → MvPolynomial (Fin 2) E} {D : ℕ}

private def triad : Fin 3 ↪ Slot :=
  ⟨![(0,0),(1,0),(1,1)], by decide⟩

/-- For any selected common value algebraic over each row's input pair, the
sampled stage-field curvature is unary-algebraic over the common value. -/
theorem curvature_alg (h : Generic k E L u q D) (z : L) (d : Frame k (u (0,0)) (u (1,0)))
    (hu : IsAlgebraic (adjoin k {u (0,0),u (1,0)}) z)
    (hv : IsAlgebraic (adjoin k {u (0,1),u (1,1)}) z) : IsAlgebraic k⟮z⟯ (d.J z) := by
  have h₂ : u ∘ cross (fun _ => 0) = ![u (0,0),u (1,0)] := by ext i; fin_cases i <;> rfl
  have h₃ : u ∘ triad = ![u (0,0),u (1,0),u (1,1)] := by ext i; fin_cases i <;> rfl
  exact algebraic_curvature d (h₂ ▸ h.crossPair (fun _ => 0)) (h.unary (0,1)) (h.algebraic 0)
    (h.unary (1,1)) (h.algebraic 1) (h₃ ▸ h.triple triad) hu hv

end Erdos104.ESCapture.Generic
