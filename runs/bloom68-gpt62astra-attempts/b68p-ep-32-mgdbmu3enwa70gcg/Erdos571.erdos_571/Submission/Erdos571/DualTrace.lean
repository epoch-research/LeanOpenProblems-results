import Submission.Erdos571.DualTraceVertex
import Submission.Erdos571.DualTraceNorm

/-! Trace estimates for bounded edge lists (equations (1) and (3)). -/
namespace E571Work.Dual
open Matrix Finset
noncomputable section
open scoped Classical
variable {V M : Type} [Fintype V] [Fintype M] (H : Host V M)
variable {b B : ℕ} {D : ℝ}

/-- Moving the powers to one side of the mark gives `tr(S A^(2s))`. -/
theorem mark_trace_le_trace_markSquare (p q s : ℕ) (hs : p+q = 2*s) :
    (∑ c, (markM H c * (adjM H)^p * markM H c * (adjM H)^q).trace) ≤
      (markSquare H * (adjM H)^(2*s)).trace := by
  rw [markSquare, Finset.sum_mul, Matrix.trace_sum]
  exact sum_le_sum fun c _ ↦ trace_gap_le (adjM_isSymm H) (markM_isSymm H c) p q s hs

/-- Two specified edge slots, with intervening gaps `p` and `q`. No strict
positivity of degrees or of the total gap length is needed. -/
theorem mark_trace_le (hb : Bounded H b B) (hD : ∀ v, (H.G.degree v : ℝ) ≤ D)
    (p q s : ℕ) (hs : p+q = 2*s) :
    (∑ c, (markM H c * (adjM H)^p * markM H c * (adjM H)^q).trace) ≤
      (b:ℝ)*B*D*W H s :=
  (mark_trace_le_trace_markSquare H p q s hs).trans (trace_markSquare_le H hb hD s)

/-- Exact trace identity for a specific-slot, specific-mark square sum. -/
theorem μmark_sum_sq_trace (hf : MarkFormula H) (j : ℕ) (i : Fin (j+1)) :
    (∑ x, ∑ y, ∑ c, μmark H (j+1) i x y c ^ 2) =
      ∑ c, (markM H c * (adjM H)^(2*i.val) * markM H c * (adjM H)^(2*(j-i.val))).trace := by
  simp_rw [hf (j+1) i, Nat.add_sub_cancel]
  calc _ = ∑ x, ∑ c, ∑ y, (((adjM H)^i.val * markM H c * (adjM H)^(j-i.val)) x y)^2 :=
         sum_congr rfl fun _ _ ↦ sum_comm
       _ = _ := by
         rw [sum_comm]; apply sum_congr rfl; intro c _
         simpa only [two_mul] using split_sum_sq_trace (adjM_isSymm H) (markM_isSymm H c) i.val (j-i.val)

/-- The marked walk moment bound (3), including both endpoint slots and
`j = 0`. Only the route-to-matrix identity `MarkFormula` is used. -/
theorem markMoment_of_markFormula (hb : Bounded H b B) (hD : ∀ v, (H.G.degree v : ℝ) ≤ D)
    (hf : MarkFormula H) : MarkMoment H D b B := by
  intro j i
  rw [μmark_sum_sq_trace H hf]
  exact mark_trace_le H hb hD _ _ j (by have := i.isLt; omega)

end
end E571Work.Dual
