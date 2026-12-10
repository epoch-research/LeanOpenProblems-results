import Submission.Proof.G23
import Submission.Proof.SelMass1

/-! Denominator-loss form of the critical square-root Selberg upper bound. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.BT23
open Finset Real SelMass1
open Erdos970.Harmonic23 (mass mass_sum_harmonic)

/-- Uniform in the signed interval and in every cutoff `z ≥ R`. -/
theorem critical : ∃ C > (0:ℝ), ∀ (z H R : ℕ) (a : ℤ), 4≤R → R≤z → R^2≤H → C<log R →
    (((Ico a (a+H)).filter fun b ↦ ∀ p∈z.primesLE, ¬(p:ℤ) ∣ b).card:ℝ) ≤ H/(log R-C) := by
  let C := (exp 2)^2
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,fun z H R a _ hz hR hc ↦ ?_⟩
  have hL := SelMass1.G_ge z.primesLE R (fun _ ↦ Nat.prime_of_mem_primesLE)
    (fun p hp h ↦ Nat.mem_primesLE.2 ⟨hp.trans hz,h⟩)
  have hsum : (∑ d∈Icc 1 R, mass d) = ∑ n∈Ioc 0 R with Squarefree n, (n.totient:ℝ)⁻¹ := by
    rw [sum_filter,←Icc_add_one_left_eq_Ioc]; rfl
  obtain ⟨_,_,hh⟩ := mass_sum_harmonic
  have hlog : log R ≤ harmonic R := by simpa using log_le_harmonic_floor (R:ℝ) (Nat.cast_nonneg _)
  have hG := hlog.trans (((hh R).1.trans_eq hsum).trans hL)
  have hG0 := (hC.trans hc).trans_le hG
  have hR' : (R:ℝ)^2 ≤ H := by exact_mod_cast hR
  have hraw := SelMass1.selberg_bound a H z.primesLE R (fun _ ↦ Nat.prime_of_mem_primesLE)
  rw [le_div_iff₀ (sub_pos.2 hc)]
  apply le_of_mul_le_mul_right (a:=(G z.primesLE R)^2) _ (sq_pos_of_pos hG0)
  rw [mul_right_comm]
  have he : ((R:ℝ)*exp 2)^2 ≤ (H:ℝ)*C := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hR' hC.le
  have hgt := sub_le_sub_right (c:=C) hG
  have hg : (G z.primesLE R+C)*(log R-C) ≤ (G z.primesLE R)^2 := calc
    _ ≤ (G z.primesLE R+C)*(G z.primesLE R-C) := mul_le_mul_of_nonneg_left hgt (by positivity)
    _ ≤ _ := by nlinarith [sq_nonneg C]
  calc
    _ ≤ ((H:ℝ)*G z.primesLE R+((R:ℝ)*exp 2)^2)*(log R-C) := mul_le_mul_of_nonneg_right hraw (sub_nonneg.2 hc.le)
    _ ≤ ((H:ℝ)*G z.primesLE R+H*C)*(log R-C) := by gcongr
    _ = (H:ℝ)*((G z.primesLE R+C)*(log R-C)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)

#print axioms critical
end Erdos970.BT23
