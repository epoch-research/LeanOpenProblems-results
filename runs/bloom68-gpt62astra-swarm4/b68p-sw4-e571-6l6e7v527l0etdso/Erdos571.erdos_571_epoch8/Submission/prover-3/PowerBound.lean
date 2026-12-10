import Submission.UltraGraph

/-! Interpolate geometric sequences of constructions using the monotonicity of extremal density. -/

open Filter SimpleGraph Asymptotics

namespace Erdos571.Lower
noncomputable section

lemma choose_two_scale (n m L : ℕ) (hn : 2 ≤ n) (h : m ≤ L * n) :
    (m.choose 2 : ℝ) ≤ (2 * (L : ℝ)^2) * (n.choose 2 : ℝ) := by
  have h' : (m : ℝ) ≤ (L : ℝ) * n := by exact_mod_cast h
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn'' : (n : ℝ)^2/2 ≤ 2 * (n.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.mpr hn')]
  calc
    _ ≤ (m : ℝ)^2 / 2 := by rw [Nat.cast_choose_two]; nlinarith [Nat.cast_nonneg (α:=ℝ) m]
    _ ≤ ((L : ℝ)*n)^2 / 2 := by gcongr
    _ = (L : ℝ)^2 * ((n : ℝ)^2/2) := by ring
    _ ≤ (L : ℝ)^2 * (2 * (n.choose 2 : ℝ)) := by gcongr
    _ = _ := by ring

lemma interpolate_powers {W : Type} {b c : ℕ} (H : SimpleGraph W) (hb : 0 < b)
    (hpow : ∀ᶠ m : ℕ in atTop, (2^m)^(b + c) ≤ extremalNumber (2*(2^m)^b) H) :
    (fun n : ℕ => (n : ℝ) ^ (((b:ℝ)+c)/b)) =O[atTop] (fun n : ℕ => (extremalNumber n H : ℝ)) := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp hpow
  let Q := 2^b
  let L := 2*Q
  let r : ℝ := ((b : ℝ)+c)/b
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hQ : 1 < Q := one_lt_pow₀ (by decide) (by omega)
  refine IsBigO.of_bound (2 * (L : ℝ)^2) ?_
  filter_upwards [eventually_ge_atTop (max 2 (Q^k))] with n hn
  have hn2 : 2 ≤ n := (le_max_left ..).trans hn
  have hn0 : n ≠ 0 := by omega
  let m := Nat.log Q n + 1
  let y := 2^m
  let M := 2*y^b
  have hkm : k ≤ m := (Nat.le_log_of_pow_le hQ ((le_max_right ..).trans hn)).trans (Nat.le_succ _)
  have hy : y^b = Q^m := by dsimp [y, Q]; rw [← pow_mul, ← pow_mul, mul_comm]
  have hnM : n < y^b := hy ▸ (Nat.log_lt_iff_lt_pow hQ hn0).mp (Nat.lt_succ_self _)
  have hMn : M ≤ L*n := by
    dsimp only [M,L]; rw [hy, mul_assoc]
    exact Nat.mul_le_mul_left _ <| by
      rw [show Q^m = Q*Q^(Nat.log Q n) by simp [m, pow_succ, mul_comm]]
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hn0)
  have hnm : n ≤ M := by dsimp [M]; omega
  have hdens := antitoneOn_extremalNumber_div_choose_two H hn2 (hn2.trans hnm) hnm
  have hnp : (0:ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn2
  have hmp : (0:ℝ) < M.choose 2 := by exact_mod_cast Nat.choose_pos (hn2.trans hnm)
  have hh : (extremalNumber M H : ℝ)*(n.choose 2 : ℝ) ≤ (extremalNumber n H : ℝ)*(M.choose 2 : ℝ) :=
    (div_le_div_iff₀ hmp hnp).mp hdens
  have hmain : (n : ℝ)^r ≤ (extremalNumber M H : ℝ) := by
    calc
      _ ≤ ((y:ℝ)^b)^r := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnM.le) hr
      _ = (y:ℝ)^(b+c) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg y), ← Real.rpow_natCast]
        congr 1
        dsimp [r]
        push_cast
        field_simp
      _ ≤ _ := by exact_mod_cast hk m hkm
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  apply le_of_mul_le_mul_right _ hnp
  calc
    _ ≤ (extremalNumber M H : ℝ) * (n.choose 2 : ℝ) := by gcongr
    _ ≤ (extremalNumber n H : ℝ) * (M.choose 2 : ℝ) := hh
    _ ≤ (extremalNumber n H : ℝ) * ((2 * (L:ℝ)^2) * (n.choose 2 : ℝ)) := by
      gcongr; exact choose_two_scale _ _ _ hn2 hMn
    _ = _ := by ring

end
end Erdos571.Lower
