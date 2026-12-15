import Submission.ZDiag
import Submission.ZMoment
import Submission.ZSample
import Submission.ZFour
import Submission.ZLift
import Submission.ZSignal

/-!
# Compression of the exceptional residue classes

We choose a fixed number `k` of required large factors before taking the
scale `b` large. The moment order `n` grows with `b`, but `k` can be
chosen so that `n` remains a sufficiently small multiple of `b`.
-/

set_option autoImplicit false
namespace E970.Zip
open Filter Finset Real

private lemma orderChoice (a C : ℕ) : ∃ k : ℕ, ∀ᶠ b : ℕ in atTop,
    ∃ n : ℕ, Even n ∧ 0 < n ∧ C*b ≤ k*n ∧ (2*a+16)*n ≤ b/100 := by
  let q := (2*a+16)*200
  have hq : 0 < q := by unfold q; positivity
  generalize heq : q = r at *
  refine ⟨C*r, ?_⟩
  filter_upwards [eventually_ge_atTop ((2:ℕ)*r)] with b hb
  refine ⟨2*(b/r), even_two_mul _, ?_, ?_, ?_⟩
  · have : 0 < b / r := Nat.div_pos (show r ≤ b by omega) hq
    omega
  · rw [mul_assoc]
    apply Nat.mul_le_mul_left
    have hdiv := Nat.div_add_mod b r
    have := Nat.mod_lt b hq
    rw [mul_left_comm]
    omega
  · rw [Nat.le_div_iff_mul_le (by decide : 0 < 100)]
    calc
      _ = r * (b/r) := by rw [← heq]; unfold q; ring
      _ ≤ b := Nat.mul_div_le b r

theorem compression : Compression := by
  intro a C ha hc
  obtain ⟨k, hk⟩ := orderChoice a C
  filter_upwards [signal a k ha, hk, eventually_ge_atTop (100*(2*a+10))]
    with b h hb hb'
  obtain ⟨n, he, hn, hkn, hn'⟩ := hb
  have hb1 : b ≤ C*b := Nat.le_mul_of_pos_left b hc
  have ht := lifting sampling fdisc (moments diag)
  filter_upwards [h (C*b) hb1, ht a k (C*b) n (by omega) he hn hkn,
    eventually_ge_atTop (1:ℝ)] with T hsig hl hT P x hP hPb hx₁ hx₂ hsize
  obtain ⟨w, hw, hw'⟩ := hsig P x hP hPb hx₁ hx₂ hsize
  have hPT : P ≤ T^(C*b) := le_trans (show P ≤ 2*P^2 by nlinarith) (hx₁.trans hx₂)
  obtain ⟨F, hF, hD, hu⟩ := hl P x hP hPT (valS T (C*b) k) (Subset.refl _) w hw
  refine ⟨F, hF, ?_, ?_⟩
  · intro D hDF
    exact (hD _ hDF).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hT hn') (by linarith))
  · intro u hbad
    obtain ⟨D, hDF, hhits⟩ := hu u (le_trans hbad (Nat.cast_le.mpr (card_le_card (by
      intro p hp
      obtain ⟨hp, hp'⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hp, hw' u p hp hp'⟩))))
    refine ⟨D, hDF, le_trans ?_ hhits⟩
    apply div_le_div_of_nonneg_left (by linarith) (by positivity)
    exact pow_le_pow_right₀ hT (by omega)

end E970.Zip
