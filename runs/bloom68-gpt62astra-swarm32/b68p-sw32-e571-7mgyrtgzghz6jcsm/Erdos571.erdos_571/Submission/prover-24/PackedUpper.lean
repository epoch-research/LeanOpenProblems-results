import Submission.AnchorNumeric
import Submission.Regularization

/-! # Uniform upper bounds from packed anchored shadows -/

namespace Erdos571
open SimpleGraph Filter Asymptotics

/-- The two-pole length-`m+1` shadow changes an upper exponent `1+x` into
`1+1/(m+2-x)`. The statement uses the form of the exponent needed by the rational recursion. -/
theorem anchored_uniform_of_packed {W W' : Type*} {H : SimpleGraph W} {H' : SimpleGraph W'}
    {m : ℕ} {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1)
    (hold : ∃ A : ℝ, ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ A*(n : ℝ)^(1+x))
    (hpack : PackedShadowBound (m+1) H H') :
    ∃ A : ℝ, ∀ n : ℕ, (extremalNumber n H' : ℝ) ≤ A*(n : ℝ)^(1+((m:ℝ)+2-x)⁻¹) := by
  obtain ⟨A,hA⟩ := hold
  have hBig : (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(1+x)) := by
    refine IsBigO.of_bound A <| .of_forall fun n => ?_
    simpa only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.rpow_nonneg n.cast_nonneg _)] using hA n
  have hq : 0 < ((↑(m+1 : ℕ) : ℝ)+1-x)⁻¹ := by
    apply inv_pos.mpr
    linarith [Nat.cast_nonneg (α:=ℝ) (m+1)]
  have hBig' := Regularization.isBigO_of_bipartite_almostRegular hq H'
    (regular_bound_of_packed hx₀ hx₁ hBig hpack)
  obtain ⟨C,_,hC⟩ := uniform_extremal_bound H' (by linarith : 0 ≤ 1+((↑(m+1 : ℕ) : ℝ)+1-x)⁻¹) hBig'
  have hq' : (↑(m+1 : ℕ) : ℝ)+1 = (m : ℝ)+2 := by push_cast; ring
  exact ⟨C, by simpa only [hq'] using hC⟩

end Erdos571

