import Submission.RouteDef

/-! # Iterated propagation to both parities -/

set_option autoImplicit false
noncomputable section
namespace E970.Tree
open Filter

private lemma weakenBand {Y : ℝ} {Z : ℕ} {F : Fund} {b : Bool} {m m' L L' T H H' : ℝ}
    (hY : 0 < Y) (h : AtBand Y Z F b m L T H)
    (hm : m' ≤ m) (hL : L ≤ L') (hH : H' ≤ H) :
    AtBand Y Z F b m' L' T H' := by
  intro d z hn hz hl ht hu
  refine le_trans ?_ (h d z hn hz (hL.trans hl) ht
    (hu.trans (mul_le_mul_of_nonneg_right hm hn.live.log_pos.le)))
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hH (div_nonneg hY.le (Nat.cast_nonneg d))) (sq_nonneg _)

/-- After the first lift we have a common sector for both parities. Each
subsequent lift doubles its lower scale, leaving the upper scale arbitrary. -/
private lemma reach_aux (hl : Lift) (n : ℕ) :
    ∃ M c : ℝ, 1 ≤ M ∧ 0 < c ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (Y : ℝ) (Z : ℕ) (F : Fund) (T H : ℝ),
        0 < Y → Carry Y Z F L → 0 ≤ H → AtBand Y Z F true 2.04 L T H →
          ∀ b, AtBand Y Z F b (2.04 + (n : ℝ)/2) (M*L) T (c*H) := by
  induction n with
  | zero =>
    obtain ⟨c, hc, hstep⟩ := hl 2.04 le_rfl
    refine ⟨2, min 1 c, by norm_num, lt_min zero_lt_one hc, ?_⟩
    filter_upwards [hstep, eventually_ge_atTop (0 : ℝ)] with L hs hL
    intro Y Z F T H hY hC hH h b
    cases b with
    | false =>
      exact weakenBand hY (hs Y Z F true T H hY hC hH h) (by norm_num) le_rfl
        (mul_le_mul_of_nonneg_right (min_le_right 1 c) hH)
    | true =>
      refine weakenBand hY h (by norm_num) (by linarith) ?_
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left 1 c) hH
  | succ n ih =>
    obtain ⟨M, c, hM, hc, hprev⟩ := ih
    obtain ⟨k, hk, hstep⟩ := hl (2.04 + (n : ℝ)/2) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    refine ⟨2*M, k*c, by linarith, mul_pos hk hc, ?_⟩
    obtain ⟨L₀, hs⟩ := eventually_atTop.1 hstep
    filter_upwards [hprev, eventually_ge_atTop L₀, eventually_ge_atTop (0 : ℝ)] with L hp hl₀ hL
    intro Y Z F T H hY hC hH h b
    have hLM : L ≤ M*L := le_mul_of_one_le_left hL hM
    have hC' : Carry Y Z F (M*L) :=
      ⟨hC.nonneg, fun b d z hn hz ht ↦ hC.step b d z hn hz (hLM.trans ht)⟩
    have hb := hs (M*L) (hl₀.trans hLM) Y Z F (!b) T (c*H) hY hC' (mul_nonneg hc.le hH)
      (hp Y Z F T H hY hC hH h (!b))
    rw [Nat.cast_succ, show 2.04 + ((n : ℝ) + 1)/2 = 2.04 + (n : ℝ)/2 + 0.5 by ring,
      mul_assoc 2 M L, mul_assoc k c H]
    simpa only [Bool.not_not] using hb

theorem reach (hl : Lift) : Reach := by
  intro C _
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (C - 2.04))
  have hm : C ≤ 2.04 + (n : ℝ)/2 := by linarith
  obtain ⟨M, c, hM, hc, hprop⟩ := reach_aux hl n
  refine ⟨2*M, c, by linarith, hc, ?_⟩
  filter_upwards [hprop] with L hp
  intro Y Z F H hY hC hH h b
  exact weakenBand hY (hp Y Z F (2*M*L) H hY hC hH h b) hm (le_of_eq (by ring)) le_rfl

end E970.Tree
