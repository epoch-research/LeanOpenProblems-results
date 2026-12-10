import Submission.E1Row
import Submission.E1Digits

/-! # Congruence and size bounds for the signed row -/

namespace SumDistinctCycle
open Finset

private theorem scale_modEq_one {M : ℕ} (p : Params M) {j : ℕ} (hj : j ≤ p.m) :
    (scale p.R j : ℤ) ≡ 1 [ZMOD (M : ℤ)] := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hr : (p.R j : ℤ) ≡ 1 [ZMOD (M : ℤ)] := (Int.modEq_of_dvd (p.hmod j hj)).symm
    rw [scale_succ, Nat.cast_mul]
    simpa only [mul_one] using (ih (Nat.le_of_succ_le hj)).mul hr

private theorem digit_modEq (M i : ℕ) : digit M i ≡ (2 : ℤ)^i - 1 [ZMOD (M : ℤ)] := by
  apply Int.modEq_of_dvd
  exact ⟨if M ≤ i then 2^(i-M) else 0, by unfold digit; ring⟩

theorem weight_dvd {M : ℕ} (p : Params M) (u : Pos) (hu : u ∈ positions p) :
    (M : ℤ) ∣ weight p u - 1 := by
  obtain ⟨j, i⟩ := u
  have hj := ((mem_positions p j i).mp hu).1
  have hs := (scale_modEq_one p hj).mul_right ((2 : ℤ)^i)
  have hd := digit_modEq M i
  refine Int.ModEq.dvd (Int.ModEq.symm ?_)
  by_cases h : j < p.m
  · simpa [weight, h] using hs.sub ((scale_modEq_one p (Nat.succ_le_of_lt h)).mul hd)
  · have hc : (M : ℤ) - 1 ≡ -1 [ZMOD (M : ℤ)] := by
      simpa only [zero_sub] using (Int.modulus_modEq_zero (n := (M : ℤ))).sub_right 1
    simpa [weight, h] using hs.add (hc.mul hd)

private theorem sum_two_pow_le (l : ℕ) : (∑ i ∈ range l, (2 : ℤ)^i) ≤ 2^l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ, pow_succ, mul_two]
    exact add_le_add ih le_rfl

theorem weights_bound {M : ℕ} (hM : 2 ≤ M) (p : Params M) :
    (∑ u ∈ positions p, |weight p u|) ≤ (32 : ℤ)*2^(positions p).card := by
  -- The digit coefficient uses the next scale except in the last block.
  let c (j : ℕ) := if j < p.m then scale p.R (j+1) else M
  have hbit (j i : ℕ) : |weight p ⟨j, i⟩| ≤ ((scale p.R j : ℤ) + c j) * 2^i := by
    obtain ⟨hd0, hd⟩ := digit_bounds hM i
    by_cases hj : j < p.m
    · simp only [weight, c, if_pos hj, add_mul]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ (scale p.R j : ℤ) * 2^i),
        abs_of_nonneg (mul_nonneg (Int.natCast_nonneg _) hd0)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (by positivity))
    · have hm : 0 ≤ (M : ℤ) - 1 := by omega
      simp only [weight, c, if_neg hj, add_mul]
      rw [abs_of_nonneg (add_nonneg (by positivity) (mul_nonneg hm hd0))]
      exact add_le_add le_rfl (mul_le_mul (by omega) hd hd0 (Int.natCast_nonneg M))
  have hblock (j : ℕ) : (∑ i ∈ range (p.L j), |weight p ⟨j, i⟩|) ≤
      (scale p.R j : ℤ) * 2^(p.L j) + (c j : ℤ) * 2^(p.L j) := by
    refine (sum_le_sum fun i (_ : i ∈ range (p.L j)) => hbit j i).trans ?_
    rw [← mul_sum, ← add_mul]
    exact mul_le_mul_of_nonneg_left (sum_two_pow_le _) (by positivity)
  have hc : (∑ j ∈ range (p.m+1), (c j : ℤ) * 2^(p.L j)) =
      (∑ j ∈ range p.m, (scale p.R (j+1) : ℤ) * 2^(p.L j)) + (M : ℤ) * 2^(p.L p.m) := by
    rw [sum_range_succ]
    exact congrArg₂ (· + ·) (sum_congr rfl fun j hj => by simp [c, mem_range.mp hj]) (by simp [c])
  rw [card_positions, positions, sum_sigma]
  refine (sum_le_sum fun j (_ : j ∈ range (p.m+1)) => hblock j).trans ?_
  rw [sum_add_distrib, hc, ← add_assoc]
  exact_mod_cast p.hspan

theorem mod_le_count {M : ℕ} (hM : 33 ≤ M) (p : Params M) : M ≤ 2^(positions p).card := by
  have hE : 0 < p.E := by
    by_contra hn
    have hzero : p.E = 0 := by omega
    have hL (j : ℕ) (hj : j ≤ p.m) : p.L j = 0 := by
      have he := p.hE j hj
      simpa [hzero] using he
    have hsum : (∑ j ∈ range (p.m+1), p.L j) = 0 :=
      sum_eq_zero fun j hj => hL j (Nat.le_of_lt_succ (mem_range.mp hj))
    have hs := p.hspan
    rw [hsum, hL p.m le_rfl] at hs
    simp only [pow_zero, mul_one] at hs
    omega
  calc
    M ≤ M * (p.m+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    _ ≤ M * (p.m+1) * p.E := Nat.le_mul_of_pos_right _ hE
    _ ≤ 2^(p.L 0) := p.herr.le
    _ ≤ 2^(positions p).card := by
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      rw [card_positions]
      exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.succ_pos p.m))

end SumDistinctCycle
