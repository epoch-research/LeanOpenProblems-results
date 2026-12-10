import Submission.Proof.Work11.RetainedScale
import Submission.Proof.Work25.ModularMode
import Submission.Proof.Work25.RealMode

/-! # Retained primitive Poisson modes after both marked primes have been pooled

Both complementary estimates are unconditional. This single inequality is uniform
in the (signed, arbitrarily large) common CRT representative and the cofactor. -/

namespace Retained11
open Finset HeightLoss11 AbelOne Erdos970.Work25
open scoped SchwartzMap

/-- The uniform constant for both estimates; it depends only on the window. -/
noncomputable abbrev modeConstant (ψ : 𝓢(ℝ,ℂ)) : ℝ := 608*amplitudeConstant ψ

lemma amplitude_nonneg (ψ : 𝓢(ℝ,ℂ)) : 0 ≤ amplitudeConstant ψ :=
  (apply_nonneg (SchwartzMap.seminorm ℝ 0 0) (momentProfile ψ)).trans (le_max_left _ _)

lemma modeConstant_nonneg (ψ : 𝓢(ℝ,ℂ)) : 0 ≤ modeConstant ψ := by
  exact mul_nonneg (by norm_num) (amplitude_nonneg ψ)

/-- A retained nonzero frequency has a uniform norm bound on its entire pair sum,
from just the actual cofactor/height geometry and CRT conditions on the two masks.
The frequency is bounded at the same time for the signed harmonic summation.

In the physical dyadic decomposition take `s` and `t` the aligned marker masks,
`a=-A`, `ψ=𝓕 Smooth7.cw`. No kernel hypotheses or frequency case selection needed. -/
theorem pq_modes (ψ : 𝓢(ℝ,ℂ)) (X H L : ℝ) (a u : ℤ) (v d P Q : ℕ)
    (s t : Finset ℕ) (h : ℤ)
    (hX : 1 ≤ X) (hL : 2 ≤ L) (hlo : L^1000 ≤ H) (hcap : H ≤ X^(1/1000:ℝ))
    (hv : 0 < v) (hd : 0 < d) (huv : IsCoprime u (v:ℤ))
    (hid : H = max 2 (max (v:ℝ) (|(u:ℝ)/v| / X)))
    (hP : X^(38/100:ℝ) ≤ P) (hQ : X^(14/100:ℝ) ≤ Q)
    (hcof : (d:ℝ) ≤ X*H^(1/100:ℝ)/(4*P*Q))
    (hs : s ⊆ Ico P (2*P)) (ht : t ⊆ Ico Q (2*Q))
    (hpair : ∀ p ∈ s, ∀ q ∈ t, (p*q).Coprime (v*d) ∧ ((p*q:ℕ):ℤ) ∣ (v:ℤ)*a-u)
    (hh : h ≠ 0) (hret : |(h:ℝ)| * (X/((d:ℝ)*P*Q)) ≤ H^(1/100:ℝ)*L) :
    |(h:ℝ)| ≤ H^(1/50:ℝ)*L ∧
      ‖∑ p ∈ s, ∑ q ∈ t, rowMode ψ (X/((d:ℝ)*p*q)) ((a:ℝ)/((d:ℝ)*p*q)) h‖ ≤
      modeConstant ψ*(P:ℝ)*Q*(1/|(h:ℝ)|)*H^(-(1/100):ℝ)*L^(-8:ℝ) := by
  have : NeZero v := ⟨hv.ne'⟩
  have : NeZero d := ⟨hd.ne'⟩
  have hX' : 0 < X := by linarith
  have hP' : 0 < P := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hX' _).trans_le hP)
  have hQ' : 0 < Q := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hX' _).trans_le hQ)
  obtain ⟨hhmax, hmode⟩ := mode_scales (a:=a) (scale_of_height hX hL hlo hcap)
    hv hd huv hid hP hQ hcof hh hret
  refine ⟨hhmax, close_scales (amplitude_nonneg ψ) (Nat.cast_nonneg P) (Nat.cast_nonneg Q)
    ((show 0 ≤ L^1000 by positivity).trans hlo) (by linarith) hmode ?_ ?_⟩
  · exact (pqMode_modular hP' hQ' hs ht hpair ψ hh X).norm_sum_le
  · intro hf hSP hSQ
    exact (pqMode_oscillation hP' hQ' hs ht hpair ψ hh X hf hSP hSQ).norm_sum_le

end Retained11
