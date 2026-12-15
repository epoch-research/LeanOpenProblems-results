import Submission.DivisorMoment
import Submission.DivisorCut

/-! # Label moment estimates from a divisor majorant -/

namespace Erdos1057
open Finset

def LabelBound (A k : ℕ) (C : ℝ) (f : ℕ → ℂ) : Prop :=
  ∀ a ∈ Ico 1 (A+1), ‖f a‖ ≤ C * (a.divisors.card:ℝ)^k

lemma card_divisors_mono_dvd {a b : ℕ} (hb : 0 < b) (hab : a ∣ b) :
    a.divisors.card ≤ b.divisors.card := by
  refine card_le_card fun d hd => ?_
  exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans hab,hb.ne'⟩

lemma one_le_divisors {a : ℕ} (ha : 0 < a) : (1:ℝ) ≤ a.divisors.card := by
  exact_mod_cast (show 0 < a.divisors.card from card_pos.mpr
    ⟨a,Nat.mem_divisors.mpr ⟨dvd_refl a,ha.ne'⟩⟩)

lemma LabelBound.loosen {A k : ℕ} {C : ℝ} {f : ℕ → ℂ} (h : LabelBound A k C f)
    (hC : 0 ≤ C) : LabelBound A (k+1) C f := by
  refine fun a ha => (h a ha).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_le_divisors (mem_Ico.mp ha).1) (Nat.le_succ _)) hC

lemma LabelBound.divisor {J k : ℕ} {C : ℝ} {u : ℕ → ℂ} (h : LabelBound J k C u)
    (hC : 0 ≤ C) (B : ℕ) : LabelBound B (k+1) C (divisorLabel J u) := by
  intro b hb
  have hb' : 0 < b := (mem_Ico.mp hb).1
  unfold divisorLabel
  rw [← sum_filter]
  have hs : ((Ico 1 (J+1)).filter (fun e => e ∣ b)) ⊆ b.divisors := fun e he =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp he).2,hb'.ne'⟩
  calc
    _ ≤ ∑ _e ∈ (Ico 1 (J+1)).filter (fun e => e ∣ b), C * (b.divisors.card:ℝ)^k := by
      refine (norm_sum_le ..).trans (sum_le_sum ?_)
      intro e he
      refine (h e (mem_filter.mp he).1).trans ?_
      have hle := card_divisors_mono_dvd hb' (mem_filter.mp he).2
      gcongr
    _ ≤ (b.divisors.card:ℝ) * (C * (b.divisors.card:ℝ)^k) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)
    _ = _ := by rw [pow_succ]; ring

lemma LabelBound.harmonic {A k : ℕ} {C : ℝ} {f : ℕ → ℂ} (h : LabelBound A k C f) :
    (∑ a ∈ Ico 1 (A+1), ‖f a‖^2 / a) ≤ C^2 * (1+Real.log A)^(2^(k*2)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (divisor_harmonic A (k*2)) (sq_nonneg C))
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [← mul_div_assoc, pow_mul, ← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h a ha) 2) (by positivity)

lemma labelNorm_bounds {P : ℝ} (hP : 1 ≤ P) {A : ℕ} {f : ℕ → ℂ}
    (h : (∑ a ∈ Ico 1 (A+1), ‖f a‖^2 / a) ≤ P) :
    labelNorm A f ≤ P * A ∧ (∑ a ∈ Ico 1 (A+1), ‖f a‖^2) ≤ P * A := by
  have hp : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hh : (∑ a ∈ Ico 1 (A+1), ‖f a‖^2) ≤ P * A := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
    rw [sum_mul]
    refine sum_le_sum fun a ha => ?_
    obtain ⟨ha₀,ha₁⟩ := mem_Ico.mp ha
    have hx : 0 < a := ha₀
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.lt_succ_iff.mp ha₁)) (by positivity)
  refine ⟨?_,hh⟩
  have hsum : 2 * labelNorm A f ≤ ∑ a ∈ Ico 1 (A+1), (‖f a‖^2 + 1) := by
    rw [labelNorm,mul_sum]
    exact sum_le_sum fun a _ => by linarith only [sq_nonneg (‖f a‖ - 1)]
  rw [sum_add_distrib,sum_const,Nat.card_Ico,Nat.add_sub_cancel,nsmul_eq_mul,mul_one] at hsum
  linarith only [hsum,hh,mul_le_mul_of_nonneg_right hP (Nat.cast_nonneg (α := ℝ) A)]

end Erdos1057
