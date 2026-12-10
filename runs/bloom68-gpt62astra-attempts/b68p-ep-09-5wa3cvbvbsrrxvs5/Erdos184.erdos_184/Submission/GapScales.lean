import Mathlib

/-! Explicit large-order choices for the power-gap locator. Write `l = log (2n)`
and `t = l^(1/4)`. We select `t² < 16^J ≤ 16 t²`. The scale budget is
checked by taking logs: even `100 log (4 (l^8)^(16^J))` is only `O(t³)`. -/
namespace EG.Gap

/-- `room` allows half the initial density to be spent on each score term;
`stop` and `power` respectively force a bounded-size parent and control the
worst reciprocal density that the locator can return. -/
structure Scales (N n : ℕ) (l : ℝ) (J : ℕ) : Prop where
  order_pos : 0 < (n : ℝ)
  log_pos : 0 < l
  room : 2*l^6 ≤ l^8
  large : 10^9 ≤ l^8
  size : (N : ℝ) ≤ n/(2*l^6)
  stop : (n : ℝ) < ((16 : ℝ)^16)^J * (n/(2*l^6))
  power : (4*(l^8)^((16 : ℕ)^J))^100 ≤ n/(2*l^6)

/-- The cutoff depends on the minimum child order `N`, not on the graph or
on which of the `J` scales witnesses the power gap. -/
theorem scales (N : ℕ) : ∃ N' : ℕ, ∀ n ≥ N', ∃ J : ℕ, Scales N n (Real.log (2*(n : ℝ))) J := by
  let T := 10^9+(N : ℝ)
  refine ⟨⌈Real.exp (T^4)⌉₊, fun n hn => ?_⟩
  have en : Real.exp (T^4) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have np : 0 < (n : ℝ) := (Real.exp_pos _).trans_le en
  let l := Real.log (2*(n : ℝ))
  have hl : T^4 ≤ l := (Real.le_log_iff_exp_le (by positivity)).2 (by linarith only [en, np])
  let t := Real.sqrt (Real.sqrt l)
  have ht : t^4 = l := by
    rw [show t^4 = (t^2)^2 by ring]
    simp only [t, Real.sq_sqrt (Real.sqrt_nonneg l), Real.sq_sqrt ((sq_nonneg (T^2)).trans
      (by simpa only [← pow_mul] using hl))]
  have htT : T ≤ t := le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (Real.sqrt_nonneg _) (ht ▸ hl)
  have big : 10^9 ≤ t := (le_add_of_nonneg_right (Nat.cast_nonneg N)).trans htT
  have t1 : 1 ≤ t := by linarith only [big]
  have tl : t ≤ l := ht ▸ le_self_pow₀ t1 (by decide : 4 ≠ 0)
  have l1 := t1.trans tl
  have lp : 0 < l := zero_lt_one.trans_le l1
  have l8 := le_self_pow₀ l1 (by decide : 8 ≠ 0)
  have room : 2*l^6 < l^8 := calc
    _ < l^2*l^6 := by
      apply mul_lt_mul_of_pos_right _ (by positivity)
      nlinarith only [big.trans tl, sq_nonneg (l-2)]
    _ = l^8 := by ring
  obtain ⟨j,hlo,hhi⟩ := exists_nat_pow_near (one_le_pow₀ (n := 2) t1) (by norm_num : 1 < (16 : ℝ))
  let J := j+1
  let d := (16 : ℕ)^J
  have dc : (d : ℝ) = (16 : ℝ)^J := by norm_cast
  have dlo : t^2 ≤ (d : ℝ) := dc ▸ hhi.le
  have dhi : (d : ℝ) ≤ 16*t^2 := by rw [dc, pow_succ]; linarith only [hlo]
  have stop : 2*l^6 < ((16 : ℝ)^16)^J := room.trans_le (calc
    l^8 = (t^2)^16 := by rw [← ht]; ring
    _ ≤ (d : ℝ)^16 := pow_le_pow_left₀ (sq_nonneg t) dlo 16
    _ = ((16 : ℝ)^16)^J := by rw [dc, ← pow_mul, ← pow_mul, Nat.mul_comm J])

  -- The coarsest possible reciprocal density is `(l^8)^d`.
  have logl : Real.log l ≤ 4*t := by
    rw [← ht, Real.log_pow]; norm_num; linarith only [Real.log_le_self (t1.trans' zero_le_one)]
  have cross : (d : ℝ)*(8*Real.log l) ≤ (16*t^2)*(8*(4*t)) :=
    mul_le_mul dhi (by linarith only [logl]) (by have := Real.log_nonneg l1; positivity) (by positivity)
  have cubic : 10^6*t^3 ≤ l := calc
    _ ≤ t*t^3 := by gcongr; linarith only [big]
    _ = l := by rw [← ht]; ring
  have logbill : Real.log (4*l^6*(4*(l^8)^d)^100) ≤ l := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    nlinarith only [Real.log_le_self (by norm_num : 0 ≤ (4:ℝ)), logl, cross, cubic,
      le_self_pow₀ t1 (by decide : 3 ≠ 0), one_le_pow₀ (n := 3) t1]
  have bill : 4*l^6*(4*(l^8)^d)^100 ≤ 2*(n : ℝ) :=
    (Real.log_le_log_iff (by positivity) (by positivity)).1 logbill
  have power : (4*(l^8)^d)^100 ≤ n/(2*l^6) := (le_div_iff₀ (by positivity)).2 (by linarith only [bill])
  have v1 := l1.trans l8
  have vbig : l^8 ≤ (l^8)^d := le_self_pow₀ v1 (by dsimp only [d]; positivity)
  have v4 : (l^8)^d ≤ 4*(l^8)^d := by linarith only [v1.trans vbig]
  refine ⟨J, np, lp, room.le, (big.trans tl).trans l8, ?_, ?_, power⟩
  · have Nt : (N : ℝ) ≤ t := (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 10^9)).trans htT
    exact (((((Nt.trans tl).trans l8).trans vbig).trans v4).trans
      (le_self_pow₀ ((v1.trans vbig).trans v4) (by decide : 100 ≠ 0))).trans power
  · rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_right stop np]

end EG.Gap
