import Submission.Common

/-! Logarithmic bounds from the prime factorizations of sums and differences. -/

namespace Erdos126Aux

open Finset

/-- A sum over `S` recovers the whole logarithm when `S` contains the support. -/
private theorem log_eq_sum_of_subset {n : ℕ} {S : Finset ℕ} (hs : n.primeFactors ⊆ S) :
    Real.log (n : ℝ) = ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  exact Finsupp.sum_of_support_subset _ hs _ (by simp)

/-- Omitting factors can only decrease the logarithmic sum. -/
private theorem sum_factorization_le_log (n : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p ≤ Real.log (n : ℝ) := by
  rw [log_eq_sum_of_subset (n := n) (S := S ∪ n.primeFactors) subset_union_right]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun p _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

/-- For each distinct pair the full log of its sum dominates the partial log of
its distance. Summing over the pairs gives nonnegative total energy. -/
theorem total_energy_nonneg {S B : Finset ℕ} (hpos : ∀ x ∈ B, 0 < x)
    (hs : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (x + y).primeFactors ⊆ S) :
    0 ≤ ∑ p ∈ S, energy p B := by
  simp only [energy, sum_mul]
  rw [sum_comm]
  apply sum_nonneg
  rintro ⟨x, y⟩ hxy
  obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hxy
  simp only [excess, sub_mul, sum_sub_distrib, sub_nonneg]
  rw [← log_eq_sum_of_subset (hs x hx y hy hne)]
  have hd : 0 < Nat.dist x y := Nat.dist_pos_of_ne hne
  have hsum : 0 < x + y := add_pos (hpos x hx) (hpos y hy)
  have hle : Nat.dist x y ≤ x + y := by unfold Nat.dist; omega
  exact (sum_factorization_le_log _ _).trans <|
    (Real.log_le_log_iff (by exact_mod_cast hd) (by exact_mod_cast hsum)).2 (by exact_mod_cast hle)

/-- After removing the common factor with `2 * a`, the sum `a + x` is still at
least half the reduced height. Its logarithm is the sum of the weights. -/
theorem log_ht_sub_le_weights {S : Finset ℕ} {a x : ℕ} (ha : 0 < a) (hx : 0 < x)
    (hs : (a + x).primeFactors ⊆ S) :
    Real.log (ht a x : ℝ) - Real.log 2 ≤ ∑ p ∈ S, wt p a x := by
  let d := (a + x).gcd (2 * a)
  let q := (a + x) / d
  have hd : d ∣ a + x := Nat.gcd_dvd_left _ _
  have hn : a + x ≠ 0 := (add_pos ha hx).ne'
  have hweights : Real.log (q : ℝ) = ∑ p ∈ S, wt p a x := by
    have hS : q.primeFactors ⊆ S := (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) hn).trans hs
    rw [log_eq_sum_of_subset hS]
    simp only [q, Nat.factorization_div hd, d, Nat.factorization_gcd hn (show 2 * a ≠ 0 by omega),
      Finsupp.tsub_apply, Finsupp.inf_apply, tsub_min, wt]
  have hg : 0 < a.gcd x := Nat.gcd_pos_of_pos_left x ha
  have hden : d ≤ 2 * a.gcd x := by
    apply Nat.le_of_dvd (by positivity)
    simpa only [d, Nat.gcd_mul_left, Nat.gcd_self_add_left, Nat.gcd_comm x a] using
      Nat.gcd_dvd_gcd_mul_left_left (a + x) (2 * a) 2
  have hht : ht a x ≤ q * 2 := by
    apply Nat.div_le_of_le_mul
    calc
      max a x ≤ a + x := by omega
      _ = q * d := (Nat.div_mul_cancel hd).symm
      _ ≤ q * (2 * a.gcd x) := Nat.mul_le_mul_left q hden
      _ = a.gcd x * (q * 2) := by ac_rfl
  have hhtpos : 0 < ht a x := Nat.div_pos ((Nat.gcd_le_left x ha).trans (le_max_left a x)) hg
  have hq : q ≠ 0 := by omega
  rw [← hweights, sub_le_iff_le_add, ← Real.log_mul (Nat.cast_ne_zero.mpr hq) two_ne_zero]
  exact Real.log_le_log (by exact_mod_cast hhtpos) (by exact_mod_cast hht)

end Erdos126Aux
