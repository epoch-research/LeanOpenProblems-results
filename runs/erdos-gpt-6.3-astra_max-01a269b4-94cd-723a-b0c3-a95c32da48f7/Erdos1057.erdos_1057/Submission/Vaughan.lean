import Mathlib

namespace Erdos1057

open ArithmeticFunction

theorem vaughan_split (U : ℕ) :
    ∃ a b c d : ArithmeticFunction ℝ,
      (∀ n, |a n| ≤ 1 + Real.log n) ∧
      (∀ n, |b n| ≤ 1 + Real.log n) ∧
      (∀ n, U^2 < n → a n = 0) ∧
      (∀ n, U^2 < n → b n = 0) ∧
      (∀ n : ℕ, |c n| ≤ (n.divisors.card : ℝ)) ∧
      (∀ n, |d n| ≤ Real.log n) ∧
      (∀ n, n ≤ U → c n = 0) ∧
      (∀ n, n ≤ U → d n = 0) ∧
      ∀ n, U < n → vonMangoldt n = (a * ArithmeticFunction.log) n -
        (b * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n + (c * d) n := by
  let M : ArithmeticFunction ℝ := moebius
  let Z : ArithmeticFunction ℝ := ArithmeticFunction.zeta
  let a : ArithmeticFunction ℝ := ⟨fun n => if n ≤ U then M n else 0, by simp⟩
  let L : ArithmeticFunction ℝ := ⟨fun n => if n ≤ U then vonMangoldt n else 0, by simp⟩
  have ha (n : ℕ) : a n = if n ≤ U then M n else 0 := rfl
  have hL (n : ℕ) : L n = if n ≤ U then vonMangoldt n else 0 := rfl
  have sub_eval (f g : ArithmeticFunction ℝ) (n : ℕ) : (f - g) n = f n - g n := by
    simp only [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply]
  have hM (n : ℕ) : |M n| ≤ 1 := by
    change |(moebius n : ℝ)| ≤ 1
    exact_mod_cast (abs_moebius_le_one (n := n))
  have ha_le (n : ℕ) : |a n| ≤ 1 := by
    rw [ha]
    split
    · exact hM n
    · simp
  have hL_le (n : ℕ) : |L n| ≤ vonMangoldt n := by
    rw [hL]
    split
    · exact (abs_of_nonneg vonMangoldt_nonneg).le
    · rw [abs_zero]; exact vonMangoldt_nonneg
  have hlog (n : ℕ) : 0 ≤ Real.log n := vonMangoldt_nonneg.trans vonMangoldt_le_log
  refine ⟨a, a * L, (M - a) * Z, vonMangoldt - L, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun n => (ha_le n).trans (le_add_of_nonneg_right (hlog n))
  · intro n
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    rw [mul_apply, Nat.sum_divisorsAntidiagonal' (fun i j => a i * L j), ← vonMangoldt_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ha_le _)).trans (hL_le i)
  · intro n hn
    have h : U < n := lt_of_le_of_lt (Nat.le_self_pow (by decide) U) hn
    rw [ha, if_neg h.not_ge]
  · intro n hn
    rw [mul_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    by_cases hi : p.1 ≤ U
    · have hj : ¬ p.2 ≤ U := by
        intro hj
        apply hn.not_ge
        rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, sq]
        exact Nat.mul_le_mul hi hj
      rw [hL, if_neg hj, mul_zero]
    · rw [ha, if_neg hi, zero_mul]
  · intro n
    rw [coe_mul_zeta_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ n.divisors, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [sub_eval, ha]
        split
        · simp
        · rw [sub_zero]; exact hM i
      _ = _ := by simp
  · intro n
    rw [sub_eval, hL]
    split
    · rw [sub_self, abs_zero]; exact hlog n
    · rw [sub_zero, abs_of_nonneg vonMangoldt_nonneg]; exact vonMangoldt_le_log
  · intro n hn
    rw [coe_mul_zeta_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨hd, hn0⟩ := Nat.mem_divisors.mp hi
    have hiU := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd).trans hn
    rw [sub_eval, ha, if_pos hiU, sub_self]
  · intro n hn
    rw [sub_eval, hL, if_pos hn, sub_self]
  · intro n hn
    -- Before evaluation the split equals the large part of von Mangoldt.
    have split_id : a * ArithmeticFunction.log - a * L * Z +
        (M - a) * Z * (vonMangoldt - L) = vonMangoldt - L := by
      have hZ : M * Z = 1 := coe_moebius_mul_coe_zeta
      have hlogZ : vonMangoldt * Z = ArithmeticFunction.log := vonMangoldt_mul_zeta
      rw [← hlogZ, sub_mul, hZ]
      ring
    rw [← sub_eval, ← ArithmeticFunction.add_apply, split_id, sub_eval, hL, if_neg hn.not_ge, sub_zero]

end Erdos1057
