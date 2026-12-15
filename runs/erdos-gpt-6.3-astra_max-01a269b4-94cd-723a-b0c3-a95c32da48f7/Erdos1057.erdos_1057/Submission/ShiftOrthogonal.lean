import Submission.ShiftCut
import Submission.Prefix

namespace Erdos1057
open Finset DirichletCharacter

noncomputable def lowCut (A B H R d : ℕ) (f g : ℕ → ℂ) : ℝ :=
  ∑ χ ∈ charsAt d with χ.conductor < R,
    ‖twistCut A B H f g χ -
      (if χ.conductor = 1 then (d.totient : ℂ) * ((H / d : ℕ) : ℂ) else 0)‖

/-- Orthogonality at `-ab` detects the divisibility of the shifted argument. -/
private lemma shift_sum_eq {d : ℕ} [NeZero d] (A B H : ℕ) (f g : ℕ → ℂ) :
    (d.totient : ℂ) * (∑ z ∈ Ico 1 (H + 1) with d ∣ z, shiftWeight A B f g z) =
      ∑ χ ∈ charsAt d, χ (-1) * twistCut A B H f g χ := by
  rw [charsAt_eq_univ]
  unfold shiftWeight twistCut boxCut
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := univ)]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm, sum_comm (s := univ)]
  refine sum_congr rfl fun b hb => ?_
  have hab : 0 < a * b := Nat.mul_pos (mem_Ico.mp ha).1 (mem_Ico.mp hb).1
  have hmem : a * b + 1 ∈ {z ∈ Ico 1 (H + 1) | d ∣ z} ↔
      a * b ≤ H - 1 ∧ d ∣ a * b + 1 := by
    rw [mem_filter, mem_Ico]
    omega
  rw [← mul_sum, sum_ite_eq]
  by_cases h : a * b ≤ H - 1
  · simp only [hmem, h, true_and, ↓reduceIte]
    have hχ (χ : DirichletCharacter ℂ d) :
        χ (-1) * (f a * χ a * (g b * χ b)) =
          χ ((-1) * ((a : ZMod d) * b)) * (f a * g b) := by
      rw [map_mul, map_mul]
      ring
    have hz : -((a : ZMod d) * b) = 1 ↔ d ∣ a * b + 1 := by
      rw [neg_eq_iff_add_eq_zero, ← ZMod.natCast_eq_zero_iff, Nat.cast_add,
        Nat.cast_mul, Nat.cast_one]
    simp_rw [hχ]
    rw [← sum_mul, sum_characters_eq, neg_one_mul]
    simp only [hz, mul_ite, ite_mul, zero_mul, mul_zero]
  · simp [hmem, h]

/-- Only the principal character contributes to the subtracted count of multiples. -/
private lemma prefix_eq_twist_sum {d : ℕ} [NeZero d] (A B H : ℕ) (f g : ℕ → ℂ) :
    (d.totient : ℂ) * prefixError (shiftWeight A B f g) d H =
      ∑ χ ∈ charsAt d, χ (-1) * (twistCut A B H f g χ -
        (if χ.conductor = 1 then (d.totient : ℂ) * ((H / d : ℕ) : ℂ) else 0)) := by
  classical
  have hcard : #{z ∈ Ico 1 (H + 1) | d ∣ z} = H / d := by
    have hi : Ico 1 (H + 1) = Ioc 0 H := by
      ext z
      rw [mem_Ico, mem_Ioc]
      omega
    rw [hi, Nat.Ioc_filter_dvd_card_eq_div]
  rw [prefixError, ← sum_filter, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
    hcard, mul_sub, shift_sum_eq]
  simp only [mul_sub, sum_sub_distrib]
  congr 1
  rw [charsAt_eq_univ]
  simp only [← eq_one_iff_conductor_eq_one, mul_ite, mul_zero]
  rw [sum_ite_eq_of_mem' _ _ _ (mem_univ _), MulChar.one_apply isUnit_one.neg, one_mul]

theorem prefix_le_cut {d : ℕ} [NeZero d] (A B H R : ℕ) (hR : 2 ≤ R) (f g : ℕ → ℂ) :
    ‖prefixError (shiftWeight A B f g) d H‖ ≤
      (lowCut A B H R d f g + levelCut A B H R d f g) / (d.totient : ℝ) := by
  have ht : (0 : ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos d))
  rw [le_div_iff₀ ht, mul_comm, ← Complex.norm_natCast, ← norm_mul, prefix_eq_twist_sum]
  let e (χ : DirichletCharacter ℂ d) := twistCut A B H f g χ -
    (if χ.conductor = 1 then (d.totient : ℂ) * ((H / d : ℕ) : ℂ) else 0)
  calc
    _ ≤ ∑ χ ∈ charsAt d, ‖χ (-1) * e χ‖ := norm_sum_le ..
    _ ≤ ∑ χ ∈ charsAt d, ‖e χ‖ := by
      refine sum_le_sum fun χ _ => ?_
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
    _ = _ := by
      rw [← sum_filter_add_sum_filter_not (charsAt d) (fun χ => χ.conductor < R)]
      simp only [not_lt]
      refine congrArg₂ (· + ·) rfl (sum_congr rfl fun χ hχ => ?_)
      have hc : χ.conductor ≠ 1 := by
        have := (mem_filter.mp hχ).2
        omega
      simp only [e, if_neg hc, sub_zero]

end Erdos1057
