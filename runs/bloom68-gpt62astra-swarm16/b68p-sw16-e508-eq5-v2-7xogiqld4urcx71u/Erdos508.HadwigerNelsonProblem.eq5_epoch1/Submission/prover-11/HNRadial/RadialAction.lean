import Submission.HNRadial.LocalIntegral
/-! Basic API for matrix-coefficient cancellation of translation actions of ℝ,
with no continuity assumption. -/
noncomputable section
namespace RadialAction
open LocalIntegral RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Unitary representation of the additive group of ℝ (as a discrete group).
Translation operators are orthogonal linear isometries on a real Hilbert space. -/
structure Rep (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  U : ℝ → H ≃ₗᵢ[ℝ] H
  zero (v : H) : U 0 v = v
  add (a b : ℝ) (v : H) : U (a+b) v = U a (U b v)
variable (T : Rep H)
lemma Rep.inner_move (a b : ℝ) (v w : H) :
    inner ℝ (T.U a v) (T.U b w) = inner ℝ (T.U (a - b) v) w := by
  rw [← (T.U b).inner_map_map (T.U (a-b) v) w, ← T.add]
  simp
/-- Weighted matrix coefficient represented as a function of bounded compact support. -/
def Rep.weightedCoeff (ψ : LocalFun) (v w : H) (u : ℝ → ℝ) : LocalFun :=
  LocalIntegral.weight ψ (fun t => inner ℝ (T.U (u t) v) w) ⟨‖v‖ * ‖w‖, fun t => by
    simpa using abs_real_inner_le_norm (T.U (u t) v) w⟩
@[simp] theorem Rep.weightedCoeff_apply (ψ : LocalFun) (v w : H) (u : ℝ → ℝ) (t : ℝ) :
    T.weightedCoeff ψ v w u t = ψ t * inner ℝ (T.U (u t) v) w := rfl
end RadialAction
