import Submission.RouteDef

/-! # Transporting a gain by comparison with the guide potential -/

set_option autoImplicit false
noncomputable section
namespace E970.Tree
open Real Finset Filter

/-- Compare the fund with the guide, scaled by the residual length. On `[T/2,T]`
the band estimate covers the sector where the guide can be positive. Above `T`
every child still has log length at least `T/2` and has smaller cutoff. -/
private lemma route_bound {Y C T L A : ℝ} {Z : ℕ} {F : Fund} {V : Test}
    (hY : 0 < Y) (hC : 0 < C) (hLT : L ≤ T) (hA : 0 ≤ A) (hf : Carry Y Z F L)
    (hb : ∀ b, AtBand Y Z F b C (T/2) T A)
    (hv : ∀ b t z, Live b t z → T/2 ≤ t →
      V b t z ≤ C/t^2 ∧ (T ≤ t → V b t z ≤ up V b t z) ∧
      (t ≤ T → log z ≤ t/C → V b t z ≤ 0))
    (b : Bool) (d z : ℕ) (hn : Node Y b d z) (hz : z ≤ Z) (ht : T/2 ≤ log (Y/d)) :
    A/C * (Y/d) * V b (log (Y/d)) z ≤ F b d z := by
  induction z using Nat.strong_induction_on generalizing b d with
  | h z ih =>
    obtain ⟨hcap, hsub, hzero⟩ := hv b _ z hn.live ht
    have ha : 0 ≤ A/C * (Y/d) := by positivity
    rcases le_total (log (Y/d)) T with h | h
    · rcases le_total (log z) (log (Y/d)/C) with hs | hs
      · exact (mul_nonpos_of_nonneg_of_nonpos ha (hzero h hs)).trans (hf.nonneg b d z)
      have hsector := (div_le_iff₀ hC).mp hs
      rw [mul_comm] at hsector
      refine (mul_le_mul_of_nonneg_left hcap ha).trans ?_
      refine le_trans (le_of_eq ?_) (hb b d z hn hz ht h hsector)
      rw [← mul_div_assoc, mul_right_comm (A/C) _ C, div_mul_cancel₀ _ hC.ne']
    refine (mul_le_mul_of_nonneg_left (hsub h) ha).trans ?_
    refine le_trans ?_ (hf.step b d z hn hz (hLT.trans h))
    rw [up, mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    have hpz := (mem_kids.mp hp).1
    have ht' := (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2)).trans (hn.half hY hp)
    refine le_trans (le_of_eq ?_) (ih p hpz (!b) (d*p) (hn.child hY hp) (hpz.le.trans hz) ht')
    -- The `1/p` in `up` precisely rescales the residual length at the child.
    rw [log_child hY hn.pos (mem_kids.mp hp).2.1.pos, Nat.cast_mul, ← div_div]
    ring

/-- Transfer the band gain to the root, losing one factor of `C` at the
terminal comparison and another in the lower bound for the guide at the root. -/
theorem route (hg : Guide) (hr : Reach) : Route := by
  obtain ⟨C, hC, hguide⟩ := hg
  obtain ⟨D, c, hD, hc, hreach⟩ := hr C hC
  have hC1 : 1 ≤ C := by linarith only [hC]
  have hC0 : 0 < C := zero_lt_one.trans_le hC1
  have hD1 : 1 ≤ D := by linarith only [hD]
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  refine ⟨D, C*D, c/C^2, hD, le_mul_of_one_le_left hD0 hC1, by positivity, ?_⟩
  filter_upwards [hreach, eventually_ge_atTop C] with L hrL hL
  have hLT : L ≤ D*L := le_mul_of_one_le_left (hC0.le.trans hL) hD1
  have hT0 := hC0.le.trans (hL.trans hLT)
  obtain ⟨V, hv⟩ := hguide (D*L) (hL.trans hLT)
  intro Y Z F H hY hl hz ht hf hH hb
  rw [mul_assoc] at ht
  have hhalf : D*L/2 ≤ log Y :=
    (half_le_self hT0).trans ((le_mul_of_one_le_left hT0 hC1).trans ht)
  have hn : Node Y true 1 Z := ⟨Nat.one_pos, rough_one Z, by simpa using hl⟩
  have hroot := (hv true _ Z hl hhalf).2.2.2 rfl ht hz
  have hbound := route_bound (V := V) hY hC0 hLT (mul_nonneg hc.le hH) hf
    (hrL Y Z F H hY hf hH hb) (fun b t z hl' ht' ↦ by
      obtain ⟨hcap, hsub, hzero, _⟩ := hv b t z hl' ht'
      exact ⟨hcap, hsub, hzero⟩) true 1 Z hn le_rfl (by simpa using hhalf)
  calc
    _ = c*H/C * Y * (1 / (C * (log Y)^2)) := by ring
    _ ≤ c*H/C * Y * V true (log Y) Z := mul_le_mul_of_nonneg_left hroot (by positivity)
    _ ≤ F true 1 Z := by simpa using hbound

end E970.Tree
