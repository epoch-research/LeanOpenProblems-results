import Submission.Erdos138Constants

/-!
# Entropy estimates for the radix parameters

The polynomial `q` is smaller than `exp (a * t)` for every fixed `a > 0`.
A fixed power of `q^(dim (C+1) t)` bounds both the primary path count and
its extra `vb` factor, giving exponential cost `exp (o(t^13))`.
-/

namespace Erdos138.Param

open Filter

private lemma patternBase_le_q (t : ℕ) : 10 * (len t + 1) ≤ q t := by
  unfold q
  have h := Nat.le_self_pow (by decide : 2 ≠ 0) (len t + 1)
  omega

/-- Even a small positive linear exponential dominates the polynomial `q`. -/
private lemma eventually_q_le_exp (a : ℝ) (ha : 0 < a) :
    ∀ᶠ t : ℕ in atTop, (q t : ℝ) ≤ Real.exp (a * t) := by
  have h := ((isLittleO_pow_exp_pos_mul_atTop 40 ha).const_mul_left 41).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 1] with t hpoly ht
  have hk : (1 : ℝ) ≤ (t : ℝ)^20 := one_le_pow₀ (mod_cast ht)
  calc
    (q t : ℝ) = 10 * ((t : ℝ)^20 + 1)^2 + 1 := by simp [q, len]
    _ ≤ 41 * (t : ℝ)^40 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ 31 * (t : ℝ)^20 + 11 by positivity)]
    _ ≤ _ := (le_abs_self _).trans (by simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hpoly)

/-- Charge all factors to the same power of `q`. The `+1` in the dimension
keeps the majorant valid when `C = 0`; the `+1` on `vb` lets us also drop it. -/
private lemma paths_succ_vb_le_pow (C t : ℕ) (ht : 0 < t) :
    paths C t * (vb C t + 1) ≤ ((q t)^(dim (C+1) t))^24 := by
  let m := dim C t
  let n := dim (C+1) t
  let A := (q t)^n
  have hmn : m ≤ n := Nat.mul_le_mul_right _ (Nat.le_succ C)
  have hn : 0 < n := Nat.mul_pos (Nat.succ_pos _) (pow_pos ht _)
  have h8 : t^8 ≤ n := (Nat.pow_le_pow_right ht (by decide : 8 ≤ 12)).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos C))
  have hfac := patternBase_le_q t
  have hq : 2 ≤ q t := by omega
  have hA : 2 ≤ A := hq.trans (Nat.le_self_pow hn.ne' _)
  have hmA : m ≤ A := hmn.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hq n))
  have hrA : rad t ≤ A := (Nat.pow_le_pow_right (by decide : 0 < 2) h8).trans
    (Nat.pow_le_pow_left hq n)
  have hqA : (q t)^m ≤ A := Nat.pow_le_pow_right (by omega) hmn
  have hstep : A^3 + 1 ≤ A^4 := by
    nlinarith only [Nat.mul_le_mul_right (A^3) hA, pow_pos (show 0 < A by omega) 3]
  have hcore : m * rad t * (q t)^m + 1 ≤ A^4 := calc
    _ ≤ A * A * A + 1 := by gcongr
    _ = A^3 + 1 := by ring
    _ ≤ _ := hstep
  have hpatterns : ((10 * (len t + 1))^12)^m ≤ A^12 := by
    rw [pow_right_comm]
    exact Nat.pow_le_pow_left ((Nat.pow_le_pow_left hfac m).trans hqA) _
  have hV : vb C t + 1 ≤ A^4 := calc
    m * (rad t)^2 + 1 ≤ A * A^2 + 1 := by gcongr
    _ = A^3 + 1 := by ring
    _ ≤ _ := hstep
  calc
    paths C t * (vb C t + 1) ≤ (A^4)^2 * A^12 * A^4 := by
      change (_^2 * ((10 * (len t + 1))^12)^m) * (vb C t + 1) ≤ _
      gcongr
    _ = A^24 := by ring

private lemma eventually_paths_succ_vb (C : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ((paths C t * (vb C t + 1) : ℕ) : ℝ) ≤ Real.exp (ε * (t : ℝ)^13) := by
  let a : ℝ := ε / (24 * (C + 1))
  have ha : 0 < a := by dsimp [a]; positivity
  filter_upwards [eventually_ge_atTop 1, eventually_q_le_exp a ha] with t ht hq
  calc
    _ ≤ ((q t : ℝ)^(dim (C+1) t))^24 := by exact_mod_cast paths_succ_vb_le_pow C t ht
    _ ≤ ((Real.exp (a * t))^(dim (C+1) t))^24 := by gcongr
    _ = Real.exp (ε * (t : ℝ)^13) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      simp only [a, dim, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp

/-- The path count including the `vb` factor has entropy `o(t^13)` for fixed `C`. -/
theorem eventually_path_vb (C : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, (paths C t : ℝ) * (vb C t : ℝ) ≤ Real.exp (ε * (t : ℝ)^13) := by
  filter_upwards [eventually_paths_succ_vb C ε hε] with t ht
  refine le_trans ?_ ht
  exact_mod_cast Nat.mul_le_mul_left (paths C t) (Nat.le_succ (vb C t))

/-- The primary path count alone has entropy `o(t^13)` for fixed `C`. -/
theorem eventually_paths (C : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, (paths C t : ℝ) ≤ Real.exp (ε * (t : ℝ)^13) := by
  filter_upwards [eventually_paths_succ_vb C ε hε] with t ht
  refine le_trans ?_ ht
  exact_mod_cast Nat.le_mul_of_pos_right (paths C t) (Nat.succ_pos (vb C t))

private lemma cast_two_pow_eq_exp (n : ℕ) :
    ((2^n : ℕ) : ℝ) = Real.exp (n * Real.log 2) := by
  simp [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- The radix grows strictly faster than the polynomial signature base. -/
theorem eventually_q_lt_rad : ∀ᶠ t : ℕ in atTop, q t < rad t := by
  filter_upwards [eventually_ge_atTop 2,
    eventually_q_le_exp (Real.log 2) (Real.log_pos (by norm_num))] with t ht hq
  have hq' : q t ≤ 2^t := by
    apply (Nat.cast_le (α := ℝ)).mp
    rwa [cast_two_pow_eq_exp, mul_comm]
  have ht' : t < t^8 := by
    simpa using Nat.pow_lt_pow_right (show 1 < t by omega) (by decide : 1 < 8)
  exact hq'.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) ht')

/-- Appending at most `2^(K*t^d)` choices to each path costs only `exp (o(t^20))`
whenever `d < 20`. -/
private lemma eventually_paths_mul_two_pow_bound {C K d : ℕ} {F : ℕ → ℕ} (hd : d < 20)
    (hF : ∀ᶠ t : ℕ in atTop, F t ≤ 2^(K * t^d)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ((paths C t * F t : ℕ) : ℝ) ≤ Real.exp (ε * (t : ℝ)^20) := by
  have hsmall := ((Asymptotics.isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) hd).const_mul_left
    ((K : ℝ) * Real.log 2)).bound (half_pos hε)
  filter_upwards [eventually_paths C (ε / 2) (half_pos hε), hF,
    tendsto_natCast_atTop_atTop.eventually hsmall, eventually_ge_atTop 1] with t hpath hF' hcost ht
  have hFexp : (F t : ℝ) ≤ Real.exp (ε / 2 * (t : ℝ)^20) := calc
    _ ≤ ((2^(K * t^d) : ℕ) : ℝ) := by exact_mod_cast hF'
    _ = Real.exp (((K : ℝ) * Real.log 2) * (t : ℝ)^d) := by
      rw [cast_two_pow_eq_exp]; congr 1; push_cast; ring
    _ ≤ _ := Real.exp_le_exp.mpr ((le_abs_self _).trans (by
      simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (t : ℝ)^20 by positivity)] using hcost))
  have hdeg : (t : ℝ)^13 ≤ (t : ℝ)^20 := by
    exact_mod_cast Nat.pow_le_pow_right ht (by decide : 13 ≤ 20)
  rw [Nat.cast_mul]
  calc
    _ ≤ Real.exp (ε / 2 * (t : ℝ)^13) * Real.exp (ε / 2 * (t : ℝ)^20) := by gcongr
    _ ≤ Real.exp (ε / 2 * (t : ℝ)^20) * Real.exp (ε / 2 * (t : ℝ)^20) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The middle-tier factor from the palette uses exactly `3*t^16` extra bits. -/
theorem eventually_mid_entropy (C : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ((paths C t * (palMax t ^ 3)^(t^13) : ℕ) : ℝ) ≤
      Real.exp (ε * (t : ℝ)^20) := by
  refine eventually_paths_mul_two_pow_bound (C := C) (K := 3) (d := 16) (by decide) ?_ ε hε
  filter_upwards [] with t
  apply le_of_eq
  rw [palMax, ← pow_mul, ← pow_mul]
  congr 1
  ring

/-- For large `t`, the polynomial factors and `dim C t` fit in the radix, so
`coeff C t ≤ (rad t)^4`. The heavy-tier factor then uses at most `24*t^18` bits. -/
private lemma eventually_heavy_factor (C : ℕ) :
    ∀ᶠ t : ℕ in atTop, (len t + 1) * (vb C t + 1) * ((2 * coeff C t + 1)^2)^(t^10) ≤
      2^(24 * t^18) := by
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop 1, eventually_q_lt_rad] with t hCt ht hq
  have hfac := patternBase_le_q t
  have hR : 2 ≤ rad t := by omega
  have hk : len t + 1 ≤ rad t := by omega
  have hm : dim C t ≤ rad t := calc
    _ ≤ t * t^12 := Nat.mul_le_mul_right _ hCt
    _ = t^13 := by ring
    _ ≤ len t := Nat.pow_le_pow_right ht (by decide : 13 ≤ 20)
    _ ≤ _ := by omega
  have hcoefFac : 10 * (len t + 1)^2 ≤ rad t := (Nat.le_succ _).trans hq.le
  have hcoeff : coeff C t ≤ (rad t)^4 := calc
    _ ≤ rad t * rad t * (rad t)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hcoefFac hm)
    _ = _ := by ring
  have hbase : 2 * coeff C t + 1 ≤ (rad t)^6 := calc
    _ ≤ 3 * (rad t)^4 := by have := pow_pos (show 0 < rad t by omega) 4; omega
    _ ≤ (rad t)^2 * (rad t)^4 := Nat.mul_le_mul_right _ ((by decide : 3 ≤ 2^2).trans
      (Nat.pow_le_pow_left hR _))
    _ = _ := by ring
  have hvc : vb C t ≤ coeff C t := by
    unfold coeff vb
    rw [mul_assoc (10 * (len t + 1)^2)]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hvb : vb C t + 1 ≤ (rad t)^6 := (show vb C t + 1 ≤ 2 * coeff C t + 1 by omega).trans hbase
  have hk' : len t + 1 ≤ (rad t)^6 := hk.trans (Nat.le_self_pow (by decide : 6 ≠ 0) _)
  have h10 : 0 < t^10 := pow_pos ht _
  calc
    _ ≤ (rad t)^6 * (rad t)^6 * (((rad t)^6)^2)^(t^10) := by gcongr
    _ = (rad t)^(12 + 12 * t^10) := by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
    _ ≤ (rad t)^(24 * t^10) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = _ := by rw [rad, ← pow_mul]; congr 1; ring

/-- Entropy of the full heavy-tier family at the length scale `t^20`. -/
theorem eventually_heavy_entropy (C : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ((paths C t * ((len t + 1) * (vb C t + 1) *
      ((2 * coeff C t + 1)^2)^(t^10)) : ℕ) : ℝ) ≤ Real.exp (ε * (t : ℝ)^20) :=
  eventually_paths_mul_two_pow_bound (by decide : 18 < 20) (eventually_heavy_factor C) ε hε

/-- The two exponents in the radix and dimension add up to `20`. -/
theorem total_eq_pow (C t : ℕ) : total C t = 2^(C * len t) := by
  rw [total, rad, dim, len, ← pow_mul]
  congr 1
  ring

/-- The raw family bound is the square of the total, exactly. -/
theorem raw_eq_pow (C t : ℕ) : raw C t = 2^(2 * C * len t) := by
  rw [raw, total_eq_pow, ← pow_mul]
  congr 1
  ring

end Erdos138.Param
