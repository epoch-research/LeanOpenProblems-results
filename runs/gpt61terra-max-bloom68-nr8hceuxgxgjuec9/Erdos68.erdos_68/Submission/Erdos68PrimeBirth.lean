import Submission.Erdos68Prime

/-! Exact prime-birth obstruction for the factorial-neighbor series. -/
namespace Erdos68PrimeBirth
open Erdos68Window Erdos68Carry

def termQ (n k : ℕ) : ℚ := (n.factorial : ℚ) / ((k.factorial : ℚ) - 1)
def L (n : ℕ) : ℤ := ∑ k ∈ Finset.Icc 2 n, (⌊termQ n k⌋ : ℤ)
def Z (n : ℕ) : ℤ := ⌈(L n : ℚ) / (n : ℚ)⌉

lemma scaledPartial_eq_sum (n : ℕ) :
    scaledPartial n = ∑ k ∈ Finset.Icc 2 n, termQ n k := by
  simp [scaledPartial, A, termQ, Finset.mul_sum, div_eq_mul_inv]

lemma C_L_bounds (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ C n - L n ∧ C n - L n < n := by
  have hlo : (L n : ℚ) ≤ scaledPartial n := by
    rw [scaledPartial_eq_sum]
    simp only [L, Int.cast_sum]
    exact Finset.sum_le_sum (fun k _ => Int.floor_le (termQ n k))
  have hhi : scaledPartial n < (L n : ℚ) + (n - 1 : ℕ) := by
    rw [scaledPartial_eq_sum]
    have h : (∑ k ∈ Finset.Icc 2 n, termQ n k) <
        ∑ k ∈ Finset.Icc 2 n, (((⌊termQ n k⌋ : ℤ) : ℚ) + 1) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.mpr hn)
        (fun k _ => Int.lt_floor_add_one (termQ n k))
    have hcard : (Finset.Icc 2 n).card = n - 1 := by rw [Nat.card_Icc]; omega
    simpa [L, Int.cast_sum, Finset.sum_add_distrib, hcard] using h
  have hc1 : scaledPartial n ≤ (C n : ℚ) := Int.le_ceil _
  have hc2 : (C n : ℚ) < scaledPartial n + 1 := Int.ceil_lt_add_one _
  have hsub : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring
  rw [hsub] at hhi
  constructor
  · exact_mod_cast (show (0 : ℚ) ≤ (C n : ℚ) - (L n : ℚ) by linarith)
  · exact_mod_cast (show (C n : ℚ) - (L n : ℚ) < (n : ℚ) by linarith)

/-- If the true ceiling has no carry at n, the purely floor-defined
quantity Z(n+1) equals the previous true ceiling. -/
lemma Z_succ_eq_C_of_no_carry (n : ℕ) (hn : 3 ≤ n) (hc : carry n = 0) :
    Z (n + 1) = C n := by
  have hr := (carry_eq_zero_iff_recurrence n).mp hc
  have hb := C_L_bounds (n + 1) (by omega)
  have hp : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by positivity
  have hrq : (C (n + 1) : ℚ) = ((n + 1 : ℕ) : ℚ) * (C n : ℚ) := by exact_mod_cast hr
  have hb0 : (0 : ℚ) ≤ (C (n + 1) : ℚ) - (L (n + 1) : ℚ) := by exact_mod_cast hb.1
  have hb1 : (C (n + 1) : ℚ) - (L (n + 1) : ℚ) < ((n + 1 : ℕ) : ℚ) := by exact_mod_cast hb.2
  unfold Z
  apply Int.ceil_eq_iff.mpr
  constructor
  · apply (lt_div_iff₀ hp).2
    nlinarith
  · apply (div_le_iff₀ hp).2
    nlinarith

/-- A single failure of the birth-index test excludes all rational values
whose reduced denominators are smaller than the index. -/
theorem birth_miss_excludes_small_denominator (p : ℕ) (hp : 4 ≤ p)
    (hmiss : ¬ (p : ℤ) ∣ Z (p + 1)) (q : ℚ) (hq : series = (q : ℝ)) :
    p ≤ q.den := by
  by_contra h
  have hden : q.den ≤ p - 1 := by omega
  have hcp : carry p = 0 := rational_implies_no_carry q hq p (by omega) (by omega)
  have hcprev : carry (p - 1) = 0 :=
    rational_implies_no_carry q hq (p - 1) (by omega) hden
  have hz : Z (p + 1) = C p := Z_succ_eq_C_of_no_carry p (by omega) hcp
  have hd : ((p - 1 + 1 : ℕ) : ℤ) ∣ C (p - 1 + 1) :=
    (carry_eq_zero_iff_dvd (p - 1) (by omega)).mp hcprev
  have heq : p - 1 + 1 = p := by omega
  rw [heq] at hd
  exact hmiss (by rw [hz]; exact hd)

/-- A failure of the prime-birth divisibility test at infinitely many primes
would establish irrationality.  This theorem does not assert that such primes
exist. -/
theorem irrational_of_infinite_prime_birth_misses
    (h : {p : ℕ | p.Prime ∧ ¬ (p : ℤ) ∣ Z (p + 1)}.Infinite) :
    Irrational series := by
  by_contra hi
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hi
  obtain ⟨p, ⟨_, hmiss⟩, hp⟩ := h.exists_gt (max q.den 4)
  have hden := birth_miss_excludes_small_denominator p (by omega) hmiss q hq
  omega

/-- A finite consistency check of the prime-birth residue. -/
theorem Z_eighteen_mod_seventeen : Z 18 % 17 = 10 := by
  norm_num [Z, L, termQ, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.factorial]

/-- The residue at 17 gives a concrete denominator exclusion. -/
theorem denominator_at_least_seventeen (q : ℚ) (hq : series = (q : ℝ)) :
    17 ≤ q.den := by
  have hmiss : ¬ (17 : ℤ) ∣ Z (17 + 1) := by
    intro hd
    have hz := Int.emod_eq_zero_of_dvd hd
    rw [Z_eighteen_mod_seventeen] at hz
    norm_num at hz
  exact birth_miss_excludes_small_denominator 17 (by norm_num) hmiss q hq

/-- The exact unrounded sum lies within `n` of the factorial-scaled series. -/
theorem unrounded_scaled_gap (n : ℕ) (hn : 3 ≤ n) :
    0 < (n.factorial : ℝ) * series - (L n : ℝ) ∧
      (n.factorial : ℝ) * series - (L n : ℝ) < n := by
  have hL : (L n : ℚ) ≤ scaledPartial n := by
    rw [scaledPartial_eq_sum]
    simp only [L, Int.cast_sum]
    exact Finset.sum_le_sum (fun k _ => Int.floor_le (termQ n k))
  have hLr : (L n : ℝ) ≤ (scaledPartial n : ℝ) := by exact_mod_cast hL
  have hs : (scaledPartial n : ℝ) = (n.factorial : ℝ) * (A n : ℝ) := by simp [scaledPartial]
  rw [hs] at hLr
  have ht := (scaled_tail_bounds n hn).1
  have ht0 : 0 < scaledTail n := by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact hpos.trans ht
  unfold scaledTail at ht0
  have hb := (C_L_bounds n (by omega)).2
  have hb' : C n - L n ≤ (n : ℤ) - 1 := by omega
  have hbr : (C n : ℝ) - (L n : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hb'
  have he := (abs_lt.mp (error_abs_lt_one n hn)).1
  unfold error at he
  constructor <;> nlinarith

#print axioms C_L_bounds
#print axioms Z_succ_eq_C_of_no_carry
#print axioms unrounded_scaled_gap
#print axioms birth_miss_excludes_small_denominator
#print axioms irrational_of_infinite_prime_birth_misses
#print axioms Z_eighteen_mod_seventeen
#print axioms denominator_at_least_seventeen
end Erdos68PrimeBirth
