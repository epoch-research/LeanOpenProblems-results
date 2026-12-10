import Submission.Proof.Hybrid11
import Submission.Proof.MobiusMode14
/-! # Power saving for nonprincipal differentiated Möbius modes -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.NonprincipalMode14
open Filter

/-- Uniform power saving on nonprincipal modes throughout a polynomial height range. -/
theorem nonprincipal (hR : Hybrid11.RealLower) (a K : ℝ) (hK : 0 ≤ K) (k : ℕ)
    (hk : (9/10 : ℝ) + (9/10 + 1/100 - 1) * k < -a) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ L^K →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, |t| ≤ L^K →
      ‖MobiusMode14.mode χ k L (1 + 1/(L : ℂ) + Complex.I*t)‖ ≤ L^(-a) := by
  let N := ⌈K + 1⌉₊
  have H := Hybrid11.hybrid Hybrid11.principal hR N
  have M := eventually_all.mpr (fun j : Fin (k+1) ↦
    Hybrid11.moment_subpower N j (1/100) (by norm_num))
  have S := MobiusMode14.mode_saving k (9/10) (1/100) a (by norm_num) (by norm_num) hk
  filter_upwards [H, M, S, eventually_ge_atTop (3 : ℝ)] with L h m s hL q _ hq χ hχ t ht
  have hL₁ : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hN : L^(K+1) ≤ L^N := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL₁ (Nat.le_ceil _)
  have hKN := (Real.rpow_le_rpow_of_exponent_le hL₁ (by linarith : K ≤ K+1)).trans hN
  have hs : 1 < (Hybrid11.point L t).re := by simp [inv_pos.mpr hLp]
  have hsize : ‖Hybrid11.point L t‖ ≤ L^(K+1) := by
    have hb := Complex.norm_le_abs_re_add_abs_im (Hybrid11.point L t)
    rw [Hybrid11.point_im, abs_of_pos (lt_trans zero_lt_one hs), Hybrid11.point_re] at hb
    rw [Real.rpow_add_one hLp.ne']
    linarith [inv_le_one_of_one_le₀ hL₁, Real.one_le_rpow hL₁ hK,
      mul_le_mul_of_nonneg_left hL (Real.rpow_nonneg hLp.le K)]
  have hsav := s q χ _ hs (h q χ (hq.trans hKN) t (ht.trans hKN) (Or.inl hχ))
    (fun j _ hj ↦ m ⟨j, by omega⟩ q χ hχ (hq.trans hKN) _ hs (hsize.trans hN))
  simpa only [Hybrid11.point, Complex.ofReal_inv, one_div] using hsav

end Erdos970.NonprincipalMode14
