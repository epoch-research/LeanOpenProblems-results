import Submission.EG.Defs

/-! # Numerical slack for the three thin reservoirs

Write `z = n^(1/1000)`. Backward sets cost `ceil(z^126)` picks per
simultaneous hit and need `ceil(z^550)` rounds. The direct sets are much
larger, so their `ceil(z^560)` rounds cost only `ceil(z^65)` each. Running
the two covers separately is important for the `.68` size at expansion `.94`.
-/
namespace EG.Reservoir
open Filter Real
noncomputable section

abbrev expansion (n : ℕ) := (n : ℝ) ^ (94/100 : ℝ)
abbrev sizeCap (n : ℕ) := (n : ℝ) ^ (68/100 : ℝ)
abbrev neighbors (n : ℕ) := (n : ℝ) ^ (56/100 : ℝ)
/-- Larger than `n^.4`; the extra load slack also permits greedy balancing of arms. -/
abbrev loadCap (n : ℕ) := (n : ℝ) ^ (54/100 : ℝ)
abbrev lengthCap (n : ℕ) := (n : ℝ) ^ (10/100 : ℝ)
abbrev banCap (n : ℕ) := (n : ℝ) ^ (54/100 : ℝ)

/-- One call of multiple hitting, uniform over at most `n^4` tests. -/
structure HitBudget (n : ℕ) (mass demand : ℝ) where
  c : ℝ
  t : ℕ
  k : ℕ
  pos : 0 < c
  frac : c ≤ 1
  density : c*n + 4*sizeCap n ≤ mass
  rounds : demand ≤ t
  time : log ((n : ℝ)^4) < c*k

/-- Common numerical hypotheses, with separate front/back hit targets. -/
structure Budget (n : ℕ) where
  a : ℝ
  b : ℝ
  c : ℝ
  T : ℝ
  k : ℕ
  order : 2 ≤ n
  large : 2 ≤ expansion n
  a_nonneg : 0 ≤ a
  early : 4*a*n ≤ (expansion n)^2
  late : 2*a ≤ expansion n
  frac : c ≤ 1
  shrink : 2*(n : ℝ)*c ≤ expansion n
  growTime : 2*(n : ℝ) ≤ k*expansion n
  shrinkTime : log (n : ℝ) < c*k
  poly : k+k ≤ n
  short : ((k+k+1 : ℕ) : ℝ) ≤ lengthCap n
  temp : 0 < T
  room : 2*(n : ℝ)*(k+k+1 : ℕ)/T + banCap n + 2*(T+2+loadCap n) < b
  back : HitBudget n a b
  front : HitBudget n (expansion n) (neighbors n)
  thin : ((back.t*back.k + front.t*front.k : ℕ) : ℝ) ≤ sizeCap n

private theorem absorb {z C : ℝ} (hz : 100 ≤ z) {i j : ℕ} (hc : C ≤ 100) (hij : i < j) :
    C*z^i ≤ z^j := calc
  _ ≤ z*z^i := mul_le_mul_of_nonneg_right (hc.trans hz) (pow_nonneg (by linarith) _)
  _ = z^(i+1) := by rw [pow_succ, mul_comm]
  _ ≤ _ := pow_le_pow_right₀ (by linarith) hij

private theorem budget_of_large (n : ℕ) (hn : 2 ≤ n) (hz : 100 ≤ (n : ℝ)^(1/1000 : ℝ))
    (hl : 4*log (n : ℝ) < (n : ℝ)^(1/1000 : ℝ)) : Nonempty (Budget n) := by
  let z := (n : ℝ)^(1/1000 : ℝ)
  change 100 ≤ z at hz
  change 4*log (n : ℝ) < z at hl
  have hz1 : 1 ≤ z := by linarith
  have hzpos : 0 < z := by linarith
  have pos (i : ℕ) := pow_pos hzpos i
  have one (i : ℕ) := one_le_pow₀ hz1 (n := i)
  have mono {i j : ℕ} (hij : i ≤ j) : z^i ≤ z^j := pow_le_pow_right₀ hz1 hij
  let P (i : ℕ) := ⌈z^i⌉₊
  have lo (i : ℕ) : z^i ≤ (P i : ℝ) := Nat.le_ceil _
  have hi (i : ℕ) : (P i : ℝ) ≤ 2*z^i := by linarith only [Nat.ceil_lt_add_one (pos i).le, one i]
  have pw (i : ℕ) : z^i = (n : ℝ)^(1/1000*(i : ℝ) : ℝ) := (rpow_mul_natCast (Nat.cast_nonneg n) _ _).symm
  have nZ : (n : ℝ) = z^1000 := by rw [pw]; norm_num
  have eZ : expansion n = z^940 := by rw [pw]; unfold expansion; norm_num
  have sZ : sizeCap n = z^680 := by rw [pw]; unfold sizeCap; norm_num
  have dZ : neighbors n = z^560 := by rw [pw]; unfold neighbors; norm_num
  have lZ : loadCap n = z^540 := by rw [pw]; unfold loadCap; norm_num
  have bZ : banCap n = z^540 := by rw [pw]; unfold banCap; norm_num
  have pZ : lengthCap n = z^100 := by rw [pw]; unfold lengthCap; norm_num
  have frac (i : ℕ) : 1/z^i ≤ 1 := (div_le_one (pos i)).2 (one i)
  have rat (i j k : ℕ) (heq : i = j+k) : (1/z^k)*z^i = z^j := by
    rw [heq, pow_add]; field_simp
  have time (i j : ℕ) (hij : i < j) : 4*log (n : ℝ) < (1/z^i)*(P j : ℝ) := by
    refine hl.trans_le ?_
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (pos i)]
    exact (show z*z^i = z^(i+1) by rw [pow_succ, mul_comm]).le.trans ((mono hij).trans (lo j))
  have duration : ((P 70 + P 70 + 1 : ℕ) : ℝ) ≤ 5*z^70 := by push_cast; linarith only [hi 70, one 70]
  let back : HitBudget n (z^879) (z^550) := {
    c := 1/z^123, t := P 550, k := P 126, pos := by positivity, frac := frac _, rounds := lo _,
    density := by
      rw [nZ, sZ, rat 1000 877 123 rfl]
      linarith only [mono (show 680 ≤ 877 by decide), absorb hz (i := 877) (j := 879) (C := 5) (by norm_num) (by decide)]
    time := by simpa only [log_pow, Nat.cast_ofNat] using time 123 126 (by decide) }
  let front : HitBudget n (expansion n) (neighbors n) := {
    c := 1/z^62, t := P 560, k := P 65, pos := by positivity, frac := frac _, rounds := dZ ▸ lo _,
    density := by
      rw [nZ, sZ, eZ, rat 1000 938 62 rfl]
      linarith only [mono (show 680 ≤ 938 by decide), absorb hz (i := 938) (j := 940) (C := 5) (by norm_num) (by decide)]
    time := by simpa only [log_pow, Nat.cast_ofNat] using time 62 65 (by decide) }
  refine ⟨{ a := z^879, b := z^550, c := 1/z^61, T := z^540, k := P 70, order := hn,
            large := ?_, a_nonneg := (pos _).le, early := ?_, late := ?_, frac := frac _, shrink := ?_,
            growTime := ?_, shrinkTime := ?_, poly := ?_, short := ?_, temp := pos _, room := ?_,
            back := back, front := front, thin := ?_ }⟩
  · rw [eZ]; linarith only [one (0:ℕ), absorb hz (i := 0) (j := 940) (C := 2) (by norm_num) (by decide), pow_zero z]
  · rw [eZ, nZ, mul_assoc, ← pow_add, ← pow_mul]
    exact absorb hz (by norm_num) (by decide)
  · rw [eZ]; exact absorb hz (by norm_num) (by decide)
  · rw [nZ, eZ, mul_assoc, mul_comm (z^1000), rat 1000 939 61 rfl]; exact absorb hz (by norm_num) (by decide)
  · rw [eZ, nZ]
    calc 2*z^1000 ≤ z^(70+940) := absorb hz (by norm_num) (by decide)
         _ = z^70*z^940 := pow_add ..
         _ ≤ _ := mul_le_mul_of_nonneg_right (lo _) (pos _).le
  · linarith only [time 61 70 (by decide), log_natCast_nonneg n]
  · have h : ((P 70 + P 70 : ℕ) : ℝ) ≤ n := by
      rw [nZ]; push_cast; linarith only [hi 70, absorb hz (i := 70) (j := 1000) (C := 4) (by norm_num) (by decide)]
    exact_mod_cast h
  · rw [pZ]; exact duration.trans (absorb hz (by norm_num) (by decide))
  · have spent : 2*(n : ℝ)*(P 70 + P 70 + 1 : ℕ)/(z^540) ≤ 10*z^530 := calc
      _ ≤ 2*(n : ℝ)*(5*z^70)/(z^540) := by gcongr
      _ = _ := by rw [nZ]; field_simp; ring
    rw [bZ, lZ]
    linarith only [spent, mono (show 530 ≤ 540 by decide), one 540,
      absorb hz (i := 540) (j := 550) (C := 20) (by norm_num) (by decide), pos 540]
  · change ((P 550 * P 126 + P 560 * P 65 : ℕ) : ℝ) ≤ sizeCap n
    rw [sZ]; push_cast
    calc _ ≤ (2*z^550)*(2*z^126) + (2*z^560)*(2*z^65) := by gcongr <;> apply hi
         _ = 4*z^676 + 4*z^625 := by ring
         _ ≤ z^680 := by linarith only [mono (show 625 ≤ 676 by decide), absorb hz (i := 676) (j := 680) (C := 8) (by norm_num) (by decide)]

/-- A single graph-independent cutoff supplies every budget, including the
hot-vertex and exhaustion inequalities. -/
theorem eventually_budget : ∀ᶠ n : ℕ in atTop, Nonempty (Budget n) := by
  have hp : (0 : ℝ) < 1/1000 := by norm_num
  have hr := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop 2, hr.eventually ((tendsto_rpow_atTop hp).eventually_ge_atTop 100),
    hr.eventually ((isLittleO_log_rpow_atTop hp).bound (by norm_num : (0 : ℝ) < 1/8))] with n hn hz hl
  apply budget_of_large n hn hz
  simp only [Real.norm_eq_abs, abs_of_nonneg (log_natCast_nonneg n), abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg n) _)] at hl
  linarith

end
end EG.Reservoir
