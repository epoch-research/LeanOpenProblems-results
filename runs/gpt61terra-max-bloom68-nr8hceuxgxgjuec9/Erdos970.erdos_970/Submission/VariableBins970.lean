import Submission.VariableSieve970
import Submission.MultiscaleBins970

/-!
# Variable orders for doubly exponential prime bins

Orders grow linearly with the distance from the terminal prime bin.  Error
budgets form a geometric progression, and the weighted sum of bin sizes is
still only linear in `log₂(k+2)`.
-/

open Finset
open scoped BigOperators
open Erdos970Quasi Erdos970Multiscale

namespace Erdos970Variable

/-- Distance of a bin from the terminal tail bin. -/
def binDistance (k : ℕ) (i : Fin (binDepth k + 2)) : ℕ :=
  binDepth k + 1 - i.val

/-- A larger odd order is used in bins farther from the terminal bin. -/
def binOrder (E k : ℕ) (i : Fin (binDepth k + 2)) : ℕ :=
  2 * (E + binDistance k i + 1) + 1

/-- Common denominator of the geometric error budgets. -/
def budgetDenominator (k : ℕ) : ℕ := 2^(binDepth k + 3)

/-- Numerator of the geometric error budget for one bin. -/
def budgetNumerator (k : ℕ) (i : Fin (binDepth k + 2)) : ℕ := 2^i.val

lemma binDistance_add (k : ℕ) (i : Fin (binDepth k + 2)) :
    binDistance k i + i.val = binDepth k + 1 := by
  have hi := i.isLt
  dsimp [binDistance]
  omega

lemma binOrder_odd (E k : ℕ) (i : Fin (binDepth k + 2)) : Odd (binOrder E k i) :=
  odd_two_mul_add_one (E + binDistance k i + 1)

lemma budgetDenominator_pos (k : ℕ) : 0 < budgetDenominator k := by
  exact Nat.two_pow_pos _

/-- The total relative-error budget is at most one half. -/
lemma budgetNumerator_sum (k : ℕ) :
    2 * (∑ i, budgetNumerator k i) ≤ budgetDenominator k := by
  let m := binDepth k
  have hsum : (∑ i : Fin (m+2), budgetNumerator k i) =
      ∑ j ∈ range (m+2), (2 : ℕ)^j := by
    change (∑ i : Fin (m+2), (fun j : ℕ ↦ (2 : ℕ)^j) i.val) = _
    exact Fin.sum_univ_eq_sum_range _ _
  change 2 * (∑ i : Fin (m+2), budgetNumerator k i) ≤ 2^(m+3)
  rw [hsum]
  have hh := sum_range_two_pow_le (m+2)
  calc
    2 * (∑ j ∈ range (m+2), (2 : ℕ)^j) ≤ 2 * 2^(m+2) := Nat.mul_le_mul_left 2 hh
    _ = 2^(m+3) := by
      rw [show m+3 = (m+2)+1 by omega, pow_succ]
      ring

/-- The selected order dominates the corresponding relative-error budget. -/
lemma binOrder_budget_power (E k : ℕ) (i : Fin (binDepth k + 2)) :
    2 * E^2 * budgetDenominator k ≤ 2^(binOrder E k i+1) * budgetNumerator k i := by
  let m := binDepth k
  let d := binDistance k i
  have hdi : d + i.val = m+1 := binDistance_add k i
  have hE : E^2 ≤ 2^(2*E) := by
    have hh : E ≤ 2^E := Nat.lt_two_pow_self.le
    calc
      E^2 ≤ (2^E)^2 := Nat.pow_le_pow_left hh 2
      _ = 2^(2*E) := by rw [← pow_mul]; congr 1; omega
  have hindex : 1+2*E+(m+3) ≤ (binOrder E k i+1)+i.val := by
    dsimp [binOrder]
    change 1+2*E+(m+3) ≤ (2*(E+d+1)+1+1)+i.val
    omega
  calc
    2 * E^2 * budgetDenominator k ≤ 2 * 2^(2*E) * 2^(m+3) := by
      dsimp [budgetDenominator, m]
      gcongr
    _ = 2^(1+2*E+(m+3)) := by
      calc
        _ = (2 : ℕ)^1 * 2^(2*E) * 2^(m+3) := by simp
        _ = _ := by rw [← pow_add, ← pow_add]
    _ ≤ 2^((binOrder E k i+1)+i.val) := Nat.pow_le_pow_right (by decide) hindex
    _ = 2^(binOrder E k i+1) * budgetNumerator k i := by
      rw [pow_add]
      rfl

/-- A weighted geometric sum, bounded independently of its length. -/
lemma weighted_geom_le (m : ℕ) :
    (∑ j ∈ range m, (m-j) * (2 : ℕ)^j) ≤ 2^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hsplit : (∑ j ∈ range m, (m+1-j) * (2 : ℕ)^j) =
        (∑ j ∈ range m, (m-j) * (2 : ℕ)^j) + ∑ j ∈ range m, (2 : ℕ)^j := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hjm := Finset.mem_range.mp hj
      have hsub : m+1-j = (m-j)+1 := by omega
      rw [hsub, add_mul, one_mul]
    rw [hsplit]
    have hg := sum_range_two_pow_le m
    have hp : 2^(m+1+1) = 4 * (2 : ℕ)^m := by
      rw [pow_succ, pow_succ]
      ring
    have hp' : (2 : ℕ)^(m+1) = 2 * 2^m := by rw [pow_succ]; ring
    rw [hp]
    simp only [Nat.add_sub_cancel_left, one_mul]
    nlinarith

/-- The sum of the unweighted regular-bin size exponents. -/
lemma regular_size_sum (m : ℕ) :
    (∑ j ∈ range (m+1), ((2 : ℕ)^j + 2)) ≤ 2^(m+2) := by
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hg := sum_range_two_pow_le (m+1)
  have hm : m+1 ≤ 2^m := Nat.lt_two_pow_self
  have hp1 : (2 : ℕ)^(m+1) = 2 * 2^m := by rw [pow_succ]; ring
  have hp2 : (2 : ℕ)^(m+2) = 4 * 2^m := by rw [pow_succ, pow_succ]; ring
  rw [hp1] at hg
  rw [hp2]
  nlinarith

/-- The variable-order cost of all regular bins is geometric rather than
`m` times the largest cost. -/
lemma regular_weighted_cost (E m : ℕ) :
    (∑ j ∈ range (m+1),
      (2*E + 2*(m+1-j) + 4) * ((2 : ℕ)^j + 2)) ≤
      (2*E+10) * 2^(m+2) := by
  have hpoint (j : ℕ) :
      (2*E + 2*(m+1-j) + 4) * ((2 : ℕ)^j+2) ≤
        (2*E+4) * ((2 : ℕ)^j+2) + 6 * ((m+1-j) * 2^j) := by
    have hp : 1 ≤ (2 : ℕ)^j := Nat.two_pow_pos j
    have hd : m+1-j ≤ (m+1-j) * (2 : ℕ)^j := by nlinarith
    nlinarith
  have hsum := Finset.sum_le_sum (s := range (m+1)) (fun j _ ↦ hpoint j)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hg := regular_size_sum m
  have hw := weighted_geom_le (m+1)
  calc
    _ ≤ (2*E+4) * (∑ j ∈ range (m+1), ((2 : ℕ)^j+2)) +
        6 * (∑ j ∈ range (m+1), (m+1-j) * (2 : ℕ)^j) := by
      simpa only [Finset.sum_add_distrib] using hsum
    _ ≤ (2*E+4) * 2^(m+2) + 6 * 2^(m+2) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hg) (Nat.mul_le_mul_left _ hw)
    _ = (2*E+10) * 2^(m+2) := by ring

/-- The sum of order times logarithmic bin cardinality is `O_E(log k)`. -/
lemma bin_cost_sum (E k : ℕ) :
    (∑ i : Fin (binDepth k + 2),
      (binOrder E k i+1) * (blockExponent k i+1)) ≤
      (20*E+88) * baseLog k := by
  let m := binDepth k
  let n := baseLog k
  have hsum : (∑ i : Fin (m+2),
        (binOrder E k i+1) * (blockExponent k i+1)) =
      (∑ j ∈ range (m+1), (2*E + 2*(m+1-j) + 4) * ((2 : ℕ)^j+2)) +
        (2*E+4) * (n+1) := by
    change (∑ i : Fin (m+2),
      (fun j : ℕ ↦ (2 * (E + (m+1-j) + 1) + 1 + 1) *
        ((if j = m+1 then n else (2 : ℕ)^j+1)+1)) i.val) = _
    rw [Fin.sum_univ_eq_sum_range
      (fun j : ℕ ↦ (2 * (E + (m+1-j) + 1) + 1 + 1) *
        ((if j = m+1 then n else (2 : ℕ)^j+1)+1)) (m+2)]
    rw [show m+2 = (m+1)+1 by omega, Finset.sum_range_succ]
    have htail : (2 * (E + (m+1-(m+1)) + 1) + 1 + 1) *
        ((if m+1 = m+1 then n else (2 : ℕ)^(m+1)+1)+1) =
        (2*E+4) * (n+1) := by simp; ring
    rw [htail]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hjne : j ≠ m+1 := by have := Finset.mem_range.mp hj; omega
    simp only [if_neg hjne]
    ring
  have hn : 1 ≤ n := baseLog_pos k
  have hm : (2 : ℕ)^m ≤ 2*n := binDepth_pow_le k
  have hm2 : (2 : ℕ)^(m+2) ≤ 8*n := by
    rw [pow_succ, pow_succ]
    nlinarith
  have hn2 : n+1 ≤ 2*n := by omega
  rw [hsum]
  calc
    _ ≤ (2*E+10) * 2^(m+2) + (2*E+4) * (n+1) :=
      Nat.add_le_add_right (regular_weighted_cost E m) _
    _ ≤ (2*E+10) * (8*n) + (2*E+4) * (2*n) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hm2) (Nat.mul_le_mul_left _ hn2)
    _ = (20*E+88) * n := by ring

/-- The number of retained subset tuples is bounded by a fixed power of
`k+2`, uniformly over every admissible set of prime factors. -/
theorem primeBlock_variable_choices_le (E k : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hcard : P.card ≤ k) :
    (Fintype.piFinset (choices (primeBlock (binDepth k) P) (binOrder E k))).card ≤
      2^((20*E+88) * baseLog k) := by
  let m := binDepth k
  let R : Fin (m+2) → Finset ℕ := primeBlock m P
  let q := binOrder E k
  have hchoice (i : Fin (m+2)) :
      (choices R q i).card ≤ 2^((q i+1) * (blockExponent k i+1)) := by
    have hcardR : (R i).card+1 ≤ 2^(blockExponent k i) :=
      primeBlock_card_succ_le k P hP hcard i
    have hr : (q i+1)+1 ≤ 2^(q i+1) := Nat.lt_two_pow_self
    calc
      (choices R q i).card ≤ ((q i+1)+1) * ((R i).card+1)^(q i+1) :=
        smallSubsets_card_le (R i) (q i+1) (R i).card le_rfl
      _ ≤ 2^(q i+1) * (2^(blockExponent k i))^(q i+1) :=
        Nat.mul_le_mul hr (Nat.pow_le_pow_left hcardR _)
      _ = 2^((q i+1) * (blockExponent k i+1)) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        ring
  calc
    (Fintype.piFinset (choices (primeBlock (binDepth k) P) (binOrder E k))).card =
        (Fintype.piFinset (choices R q)).card := rfl
    _ = ∏ i, (choices R q i).card := Fintype.card_piFinset _
    _ ≤ ∏ i : Fin (m+2), (2 : ℕ)^((q i+1) * (blockExponent k i+1)) := by
      apply Finset.prod_le_prod (by intro i hi; omega)
      intro i hi
      exact hchoice i
    _ = 2^(∑ i : Fin (m+2), (q i+1) * (blockExponent k i+1)) :=
      Finset.prod_pow_eq_pow_sum Finset.univ _ 2
    _ ≤ 2^((20*E+88) * baseLog k) :=
      Nat.pow_le_pow_right (by decide) (bin_cost_sum E k)

end Erdos970Variable
