import Submission.Erdos975PrimeCofactor975
import Submission.Erdos975HooleyWindow975
import Submission.Erdos975DeepSwitch975

/-!
# A balanced-cofactor divisor switch

This file proves finite, injective inequalities, not a summatory asymptotic.
If a complementary factor `v` has a divisor `c` with both `c` and `v/c`
strictly larger than `n`, then *every* divisor of `q` maps into the middle
of `q*v`. No coprimality is required. A finite collar inequality controls
multiplicity by the maximal ratio-two divisor window. For `v > n^3`, the
absence of a balanced cofactor is characterized by a large prime times a
factor at most `n`. The file imports no admitted specification theorem.
-/

open Finset
open Erdos975DeepSwitch975 Erdos975HooleyWindow975 Erdos975PrimeCofactor975

namespace Erdos975BalancedSwitch975

/-- Multiplication by a balanced divisor of the cofactor sends every divisor
of `q` injectively into the strict middle of `q*v`. -/
theorem balanced_cofactor_divisors
    (q v n c : ℕ) (hq : 0 < q) (hv : 0 < v)
    (hc : c ∣ v) (hnc : n < c) (hcn : n * c < v) :
    q.divisors.card ≤ (deepMiddle (q * v) n 1).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun b : ℕ => b * c)
  · intro b hb
    have hbdvd : b ∣ q := (Nat.mem_divisors.mp hb).1
    have hbpos : 0 < b := Nat.pos_of_mem_divisors hb
    have hble : b ≤ q := Nat.le_of_dvd hq hbdvd
    have hcdvd : b * c ∣ q * v := mul_dvd_mul hbdvd hc
    have hnc' : n < b * c := by
      have hcpos : 0 < c := by omega
      nlinarith
    have hmiddle : n * (b * c) < q * v := by
      have h1 := Nat.mul_lt_mul_of_pos_left hcn hbpos
      have h2 := Nat.mul_le_mul_right v hble
      nlinarith
    apply Finset.mem_filter.mpr
    exact ⟨Nat.mem_divisors.mpr ⟨hcdvd, by positivity⟩, by simpa using hnc', hmiddle⟩
  · intro b hb b' hb' heq
    have hcpos : 0 < c := by omega
    exact Nat.eq_of_mul_eq_mul_right hcpos heq

/-- Collar divisors whose complementary factor itself has a strict middle
factorization at the input scale. -/
noncomputable def balancedCollar (m n : ℕ) : Finset ℕ := by
  classical
  exact m.divisors.filter (fun q => n < q ∧ q ≤ 2 * n ∧
    ∃ c : ℕ, c ∣ m / q ∧ n < c ∧ n * c < m / q)

/-- The total divisor weight of the balanced collar is at most the number of
collar divisors times the unweighted strict middle count. -/
theorem balanced_collar_weight_le
    (m n : ℕ) (hm : 0 < m) :
    (∑ q ∈ balancedCollar m n, q.divisors.card) ≤
      (balancedCollar m n).card * (deepMiddle m n 1).card := by
  classical
  calc
    (∑ q ∈ balancedCollar m n, q.divisors.card) ≤
        ∑ _q ∈ balancedCollar m n, (deepMiddle m n 1).card := by
      apply Finset.sum_le_sum
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hqdiv : q ∣ m := (Nat.mem_divisors.mp hq'.1).1
      have hqpos : 0 < q := Nat.pos_of_mem_divisors hq'.1
      have hvpos : 0 < m / q := Nat.div_pos (Nat.le_of_dvd hm hqdiv) hqpos
      have hfac : q * (m / q) = m := Nat.mul_div_cancel' hqdiv
      obtain ⟨c, hc, hnc, hcn⟩ := hq'.2.2.2
      have h := balanced_cofactor_divisors q (m / q) n c hqpos hvpos hc hnc hcn
      simpa only [hfac] using h
    _ = (balancedCollar m n).card * (deepMiddle m n 1).card := by simp

/-- The collar multiplicity is bounded by a maximal ratio-two divisor window. -/
theorem balanced_collar_card_le_delta (m n : ℕ) (hn : 0 < n) :
    (balancedCollar m n).card ≤ windowDelta 2 m := by
  classical
  have hsub : balancedCollar m n ⊆ divisorWindow m (n : ℝ) 2 := by
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    apply Finset.mem_filter.mpr
    refine ⟨hq'.1, ?_, ?_⟩
    · exact_mod_cast hq'.2.1
    · exact_mod_cast hq'.2.2.1
  calc
    (balancedCollar m n).card ≤ (divisorWindow m (n : ℝ) 2).card :=
      Finset.card_le_card hsub
    _ ≤ windowDelta 2 m := window_count_le_delta 2 m (n : ℝ) (by exact_mod_cast hn)

/-- A finite weighted-to-unweighted bridge. It does not bound the
ratio-two window multiplicity or the unbalanced collar on average. -/
theorem balanced_collar_weight_le_delta_middle
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (∑ q ∈ balancedCollar m n, q.divisors.card) ≤
      windowDelta 2 m * (deepMiddle m n 1).card := by
  exact (balanced_collar_weight_le m n hm).trans
    (Nat.mul_le_mul_right _ (balanced_collar_card_le_delta m n hn))

/-- Above the cubic threshold, a cofactor has no strict balanced factorization
if and only if it is a large prime times a factor at most `n`. -/
theorem no_balanced_cofactor_iff_prime
    (v n : ℕ) (hn : 1 ≤ n) (hv : n * n^2 < v) :
    (¬ ∃ c : ℕ, c ∣ v ∧ n < c ∧ n * c < v) ↔
      ∃ p : ℕ, p.Prime ∧ p ∣ v ∧ n < p ∧ v / p ≤ n := by
  have hnpow : 0 < n^2 := pow_pos (by omega) _
  have hnv : n < v := lt_of_le_of_lt (Nat.le_mul_of_pos_right n hnpow) hv
  have hfree : MiddleFree v n ↔
      ¬ ∃ c : ℕ, c ∣ v ∧ n < c ∧ n * c < v := by
    constructor
    · intro h ⟨c, hc, hnc, hcn⟩
      exact (not_lt_of_ge (h c hc hnc)) hcn
    · intro h c hc hnc
      by_contra hh
      exact h ⟨c, hc, hnc, Nat.lt_of_not_ge hh⟩
  have hclass := middle_free_iff_prime_cofactor v n 0 hn hnv (by simpa using hv)
    (by intro q hq hqpos hqn; simpa using hqn)
  exact hfree.symm.trans hclass

#print axioms balanced_cofactor_divisors
#print axioms balanced_collar_weight_le
#print axioms balanced_collar_card_le_delta
#print axioms balanced_collar_weight_le_delta_middle
#print axioms no_balanced_cofactor_iff_prime

end Erdos975BalancedSwitch975
