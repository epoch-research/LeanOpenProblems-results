import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! Cofinal dyadic supply of primes `1 mod 4`. No prime number theorem is needed.
The input is nonsummability (Dirichlet's theorem in its series form) in Mathlib. -/

namespace Erdos773.PrimeBand

open Filter Finset ArithmeticFunction
open ArithmeticFunction.vonMangoldt

noncomputable section

def splitShell (k : ℕ) : Finset ℕ :=
  (Ico (4^k) (4^(k+1))).filter fun p => p.Prime ∧ (p : ZMod 4) = 1

private def prweight (n : ℕ) : ℝ :=
  (if n.Prime then residueClass (1 : ZMod 4) n else 0) / n

private theorem prweight_nonneg (n : ℕ) : 0 ≤ prweight n := by
  unfold prweight
  positivity [residueClass_nonneg (1 : ZMod 4) n]

private theorem prweight_zero_of_not {n : ℕ} (hn : ¬ (n.Prime ∧ (n : ZMod 4) = 1)) :
    prweight n = 0 := by
  by_cases hp : n.Prime
  · have hm : (n : ZMod 4) ≠ 1 := fun h => hn ⟨hp, h⟩
    simp [prweight, hp, residueClass, hm]
  · simp [prweight, hp]

private def block (k : ℕ) : ℝ := ∑ n ∈ Ico (4^k) (4^(k+1)), prweight n

private theorem block_nonneg (k : ℕ) : 0 ≤ block k := sum_nonneg fun n _ => prweight_nonneg n

private theorem block_bound (k : ℕ) : block k ≤
    ((splitShell k).card : ℝ) * (((k : ℝ)+1)*Real.log 4 / (4:ℝ)^k) := by
  calc
    block k = ∑ n ∈ splitShell k, prweight n := by
      symm
      exact sum_subset (filter_subset ..) (fun n hn h => prweight_zero_of_not
        (fun hnd => h (mem_filter.mpr ⟨hn, hnd⟩)))
    _ ≤ ∑ _ ∈ splitShell k, (((k : ℝ)+1)*Real.log 4 / (4:ℝ)^k) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hr, hp, hm⟩ := mem_filter.mp hn
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp hr
      have hb : (n : ℝ) ≤ 4^(k+1) := by exact_mod_cast hhi.le
      have ha : (4 : ℝ)^k ≤ n := by exact_mod_cast hlo
      have H : Real.log n ≤ ((k:ℝ)+1)*Real.log 4 := by
        simpa only [Real.log_pow,Nat.cast_add,Nat.cast_one, add_comm] using
          Real.log_le_log (by exact_mod_cast hp.pos) hb
      simp only [prweight, hp, ↓reduceIte, residueClass, Set.indicator_of_mem
        (show n ∈ {m : ℕ | (m : ZMod 4) = 1} from hm), vonMangoldt_apply_prime hp]
      exact div_le_div₀ (by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]) H (by positivity) ha
    _ = _ := by simp

/-- On cofinally many dyadic square scales, the prime count costs only a cubic
in the logarithm of the scale. -/
theorem frequently_many_splitShell :
    ∃ᶠ k : ℕ in atTop, 4^k ≤ (k+1)^3*(splitShell k).card := by
  by_contra h
  have hbad : ∀ᶠ k : ℕ in atTop, (k+1)^3*(splitShell k).card < 4^k := by
    simpa only [not_le] using (not_frequently.mp h)
  have hs : Summable fun k : ℕ => Real.log 4 * (1/((k:ℝ)+1)^2) := by
    apply Summable.mul_left
    simpa only [Nat.cast_add,Nat.cast_one] using
      (summable_nat_add_iff (f := fun k : ℕ => (1:ℝ) / (k:ℝ)^2) 1).2
        (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  have hsb : Summable block := by
    apply hs.of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hbad] with k hk
    rw [Real.norm_of_nonneg (block_nonneg _)]
    apply (block_bound k).trans
    have hh : ((k : ℝ)+1)^3 * ((splitShell k).card : ℝ) ≤ (4 : ℝ)^k := by
      exact_mod_cast hk.le
    have hp : 0 < (4 : ℝ)^k := by positivity
    have hm : 0 < ((k:ℝ)+1)^2 := by positivity
    rw [← mul_div_assoc, mul_one_div, div_le_div_iff₀ hp hm]
    calc
      _ = (((k : ℝ)+1)^3 * ((splitShell k).card : ℝ)) * Real.log 4 := by ring
      _ ≤ (4:ℝ)^k * Real.log 4 := mul_le_mul_of_nonneg_right hh (Real.log_nonneg (by norm_num))
      _ = _ := by ring
  apply (not_summable_residueClass_prime_div (q := 4) (a := 1) isUnit_one)
  change Summable prweight
  have hsplit (k : ℕ) : ∑ n ∈ range (4^k), prweight n = ∑ j ∈ range k, block j := by
    induction k with
    | zero => simp [prweight]
    | succ k ih =>
      rw [sum_range_succ, ← ih, ← sum_range_add_sum_Ico prweight
            (show 4^k ≤ 4^(k+1) by rw [pow_succ]; omega)]
      rfl
  apply summable_of_sum_range_le (c := ∑' j, block j) prweight_nonneg
  intro k
  calc
    ∑ n ∈ range k, prweight n ≤ ∑ n ∈ range (4^k), prweight n := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono ?_) (fun n _ _ => prweight_nonneg n)
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ]; have := Nat.one_le_pow k 4 (by omega : 0 < 4); omega
    _ = ∑ j ∈ range k, block j := hsplit k
    _ ≤ _ := hsb.sum_le_tsum _ fun i _ => block_nonneg i

end
end Erdos773.PrimeBand
