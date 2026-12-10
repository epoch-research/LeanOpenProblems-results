import Submission.TriTailBox
import Submission.TriTailFourier

/-! Rowwise §3 bridge on a bounded, nonwrapping physical word. -/
namespace Erdos773.TriCRT
open Finset
open scoped BigOperators ComplexConjugate
noncomputable section

/-- A single deterministic test certifies simultaneously the flat Fourier cap,
spatial cap, and exact residual energy. Neither the sign nor slope is restricted. -/
theorem physical_tail_row {W : ℕ} (N s : ℕ) [NeZero N] [NeZero s] (K : ℝ)
    (f : BoundedWord W) (h : ℤ) (e : ℤˣ) (θ τ : ℝ) (hW : (W:ℝ) ≤ K*N)
    (hK : 1 ≤ K) (hs : s ≤ N) (hτ : 0 < τ) (hτ' : τ ≤ 1) :
    let A := table (Bias.box W) N s e (delta f.val h) θ
    let c : ZMod s → ℂ := fun r => conj ((A - top e A τ) r)
    let ξ := turn (-(e:ℤ)*θ/s)
    ‖ξ‖ = 1 ∧ (∀ k, ‖(s:ℂ)⁻¹ * ZMod.dft c k‖ ≤ τ) ∧
    (∀ r, ‖c r‖ ≤ 20*K^2/τ) ∧
    ((l2 (A - top e A τ)^2 : ℝ) : ℂ) =
      (∑ x ∈ Bias.box W, delta f.val h x * c (x:ZMod s) * ξ^x) / (N:ℂ) := by
  intro A c ξ
  have hA (r : ZMod s) : ‖A r‖ ≤ 3*K := by
    have hn : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
    apply (norm_bounded_table_le N f h e θ r).trans ((div_le_iff₀ hn).mpr ?_)
    have hs' : (s:ℝ) ≤ N := by exact_mod_cast hs
    linarith [mul_le_mul_of_nonneg_right hK hn.le]
  refine ⟨norm_turn _, conj_tail_dft_le e A hτ.le, fun r => (conj_tail_norm_le e A hτ hA r).trans ?_,
    (tail_energy_eq_pairing e A τ).trans (table_pairing (Bias.box W) N e (delta f.val h) θ c)⟩
  apply (le_div_iff₀ hτ).mpr
  rw [add_mul, div_mul_cancel₀ _ hτ.ne']
  nlinarith [mul_le_mul_of_nonneg_left hτ' (show 0 ≤ 3*K by linarith),
    mul_nonneg (show 0 ≤ K by linarith) (sub_nonneg.mpr hK)]

end
end Erdos773.TriCRT
