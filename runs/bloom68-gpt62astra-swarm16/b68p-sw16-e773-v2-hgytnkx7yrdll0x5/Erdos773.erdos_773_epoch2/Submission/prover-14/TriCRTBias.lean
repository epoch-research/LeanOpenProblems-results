import Submission.TriCRTPeaks
import Submission.Bias

/-! Literal f152 `Bias.derivSum` API (positive exponential in radians), with
the common frequency and the normalization both converted exactly. -/
namespace Erdos773.TriCRT
open Finset
open scoped BigOperators ComplexConjugate
noncomputable section

theorem turn_eq_phase (t : ℝ) : turn t = Bias.phase (2*Real.pi*t) := rfl

theorem hat_delta_eq_derivSum (W N : ℕ) (f : ℤ → ℂ) (h : ℤ) (ξ : ℝ) :
    hat (Bias.box W) N (delta f h) ξ = Bias.derivSum W f h (-2*Real.pi*ξ) / N := by
  unfold hat Bias.derivSum delta; congr 1; apply sum_congr rfl; intro x _
  rw [turn_eq_phase]; congr 2; ring

/-- W is the radius of the *summation box*, N the Fourier normalization. They
need not coincide. The common signed radian parameter is -2π(θ+j)/Q. -/
theorem PrimitiveFrame.radian_peaks (F : PrimitiveFrame) (W N : ℕ) [NeZero N] (a : ℤ)
    (f g h : ℤ → ℂ) (θ τ : ℝ) (hn : F.row.topTriangle (Bias.box W) N
      (delta f (d₁ F.m F.n*a)) (delta g (d₂ F.m F.n*a)) (delta h (d₃ F.m F.n*a)) θ τ τ τ ≠ 0) :
    ∃ j : ZMod F.row.Q, let ω := -2*Real.pi*F.row.freq θ j
      (N:ℝ)*τ ≤ ‖Bias.derivSum W f (d₁ F.m F.n*a) (d₁ F.m F.n*ω)‖ ∧
      (N:ℝ)*τ ≤ ‖Bias.derivSum W g (d₂ F.m F.n*a) (d₂ F.m F.n*ω)‖ ∧
      (N:ℝ)*τ ≤ ‖Bias.derivSum W h (d₃ F.m F.n*a) (-d₃ F.m F.n*ω)‖ := by
  obtain ⟨j,h₁,h₂,h₃⟩ := F.ordinary_peaks _ N a f g h θ τ hn
  have H (g : ℤ → ℂ) (h : ℤ) (d : ℝ) (hp : τ ≤ ‖hat (Bias.box W) N (delta g h) (d*F.row.freq θ j)‖) :
      (N:ℝ)*τ ≤ ‖Bias.derivSum W g h (d*(-2*Real.pi*F.row.freq θ j))‖ := by
    rw [hat_delta_eq_derivSum, norm_div, Complex.norm_natCast] at hp
    rw [mul_comm, show d*(-2*Real.pi*F.row.freq θ j) = -2*Real.pi*(d*F.row.freq θ j) by ring]
    exact (le_div_iff₀ (by exact_mod_cast NeZero.pos N)).mp hp
  exact ⟨j,H _ _ _ h₁,H _ _ _ h₂,H _ _ _ h₃⟩

end
end Erdos773.TriCRT
