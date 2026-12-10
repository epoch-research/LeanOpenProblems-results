import Submission.Proof.W31.MainBase
import Submission.Proof.W31.MainTiny

/-! # Quantitative ordinary linear sieve main

The independent signed sum on the actual passed paths is estimated by elementary
prime quadrature and exact induction. The absolute error is uniform in *both*
the initial phase and the sieve endpoint, without any rate assumption on the PNT.
-/
set_option autoImplicit false
noncomputable section
namespace Pass31
open Real Finset

/-- Global comparison with the full shape-sensitive resonance-corrected envelope. -/
theorem ordinaryMain_weighted : ∃ A > (0:ℝ), ∃ B > (0:ℝ), ∃ d ≥ (1:ℝ),
    ∀ s : State, s.Good → 1 ≤ s.ell →
      |ordinaryMain s - ordinaryModel s| ≤ d*ordinaryWeight A B s := by
  obtain ⟨C,_,A,hA,B,hB,E0,_,W0,hW0,hstep⟩ := ordinaryStepPackage
  obtain ⟨d₁,hd₁,T,htiny⟩ := ordinaryMain_tiny A B hA hB W0 hW0
  let U := max (max E0 T) (Real.exp 2)
  obtain ⟨d₂,hd₂,hbot⟩ := ordinaryMain_bottom A B hA hB U
  let d := max d₁ d₂
  have hd : 1 ≤ d := hd₁.trans (le_max_left ..)
  refine ⟨A,hA,B,hB,d,hd,?_⟩
  suffices hh : ∀ w : ℕ, ∀ s : State, s.w=w → s.Good → 1 ≤ s.ell →
      |ordinaryMain s - ordinaryModel s| ≤ d*ordinaryWeight A B s from fun s hs he ↦ hh s.w s rfl hs he
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro s hsW hs hL
    have hwpos : 0 ≤ ordinaryWeight A B s := by
      apply le_trans _ (ordinaryWeight_ge_bar hA.le hL)
      unfold Profile4.bar; positivity
    by_cases he : s.E ≤ U
    · exact (hbot s hs he hL).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hwpos)
    · have hu := le_of_lt (lt_of_not_ge he)
      by_cases hw : s.w < W0
      · exact (htiny s hs (((le_max_right E0 T).trans (le_max_left ..)).trans hu) hL hw).trans
          (mul_le_mul_of_nonneg_right (le_max_left ..) hwpos)
      · apply hstep.compare hs (((le_max_left E0 T).trans (le_max_left ..)).trans hu) (le_of_not_gt hw)
          hd _ (ordinaryMain_rec s)
        intro p hp
        have hL2 : 2 ≤ s.ell := by
          apply (le_log_iff_exp_le ((Nat.cast_pos.mpr (zero_lt_two.trans_le hs.1)).trans_le hs.2)).2
          exact (le_max_right ..).trans hu
        exact ih p (hsW ▸ (mem_kids.mp hp).1) (s.child p) rfl (good_child hp)
          (le_trans (by linarith only [hL2]) (ell_half_le_child hp))

/-- The ordinary two-state signed main at every integer endpoint, to an
absolute error `O((1+log log D)/(log D)^2)` where `D = s.E` is the level. -/
theorem ordinaryMain_asymptotic : ∃ K > (0 : ℝ), ∀ s : State, s.Good → 1 ≤ s.ell →
    |ordinaryMain s - ordinaryModel s| ≤ K*(1+log s.ell)/s.ell^2 := by
  obtain ⟨A,hA,B,hB,d,hd,h⟩ := ordinaryMain_weighted
  have hdpos := zero_lt_one.trans_le hd
  refine ⟨d*(8*A+B),by positivity,fun s hs hL ↦ ?_⟩
  have hs1 := Good.one_le_param hs
  have hb : Profile4.bar s.param ≤ 1 := (inv_le_one₀ (sq_pos_of_pos (by linarith : 0 < 1+s.param))).2
    (one_le_pow₀ (by linarith : 1 ≤ 1+s.param))
  have hn := mul_le_mul_of_nonneg_left (Profile4.Hc_le_eight s.σ s.param) (mul_nonneg hA.le (log_nonneg hL))
  apply (h s hs hL).trans
  rw [ordinaryWeight, Profile4.logWeight, mul_div_assoc']
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [mul_assoc d]
  apply mul_le_mul_of_nonneg_left _ hdpos.le
  nlinarith only [hn,mul_le_mul_of_nonneg_left hb hB.le, mul_nonneg hB.le (log_nonneg hL),hA.le]

/-- Signed minorants are never very negative at natural level, even within a
bounded factor of the square-root threshold or beyond it. -/
theorem ordinaryMain_lower : ∃ K > (0:ℝ), ∀ s : State, s.Good → 1 ≤ s.ell →
    -(K*(1+log s.ell)/s.ell^2) ≤ ordinaryMain s := by
  obtain ⟨K,hK,h⟩ := ordinaryMain_asymptotic
  refine ⟨K,hK,fun s hs hL ↦ ?_⟩
  have hn : 0 ≤ ordinaryModel s := mul_nonneg (Profile4.V_pos _).le (Profile4.G_bounds _ _).1
  linarith only [(abs_le.mp (h s hs hL)).1,hn]

end Pass31
