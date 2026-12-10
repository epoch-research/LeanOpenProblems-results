import Submission.Kernel

/-! Bounds for the total signed mass and the negative mass of the prime contributions. -/

namespace Erdos126

private theorem sum_factorization_log_eq {S : Finset ℕ} {n : ℕ} (hs : n.primeFactors ⊆ S) :
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization n]
  symm
  exact Finsupp.sum_of_support_subset n.factorization hs _ (by simp)

private theorem log_nonneg_of_prime {p : ℕ} (hp : Nat.Prime p) : 0 ≤ Real.log p :=
  Real.log_nonneg (by exact_mod_cast hp.one_lt.le)

private theorem sum_factorization_log_le {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p ≤ Real.log n := by
  calc
    _ ≤ ∑ p ∈ S ∪ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      intro p hp _
      have hprime := (Finset.mem_union.mp hp).elim (hS p) Nat.prime_of_mem_primeFactors
      exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg_of_prime hprime)
    _ = _ := sum_factorization_log_eq Finset.subset_union_right

theorem delta_sum_nonpos {S : Finset ℕ} {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y)
    (hS : ∀ p ∈ S, Nat.Prime p) (hsmooth : (x+y).primeFactors ⊆ S) :
    ∑ p ∈ S, delta p x y ≤ 0 := by
  have hd := Nat.dist_pos_of_ne hxy
  have hlt : Nat.dist x y < x + y := by unfold Nat.dist; omega
  simp only [delta, sub_mul, Finset.sum_sub_distrib]
  rw [sum_factorization_log_eq hsmooth, sub_nonpos]
  exact (sum_factorization_log_le hS _).trans
    (Real.log_le_log (by exact_mod_cast hd) (by exact_mod_cast hlt.le))

/-- At one prime, taking the negative part removes exactly the common multiplicity. -/
private theorem neg_part_delta {p x y : ℕ} (hp : Nat.Prime p) (hn : x + y ≠ 0)
    (hd : Nat.dist x y ≠ 0) :
    max 0 (-delta p x y) = ((x+y).factorization p : ℝ) * Real.log p -
      (((x+y).gcd (Nat.dist x y)).factorization p : ℝ) * Real.log p := by
  simp only [delta, Nat.factorization_gcd hn hd, Finsupp.inf_apply, Nat.cast_min,
    min_mul_of_nonneg _ _ (log_nonneg_of_prime hp), ← max_sub_sub_left, sub_self, sub_mul, neg_sub]

/-- A common divisor of the sum and distance divides both doubled entries. -/
private theorem gcd_sum_dist_dvd (x y : ℕ) :
    (x+y).gcd (Nat.dist x y) ∣ 2 * x.gcd y := by
  have twice_left {q a b : ℕ} (hs : q ∣ a + b) (hd : q ∣ Nat.dist a b) : q ∣ 2 * a := by
    rcases le_total a b with h | h
    · rw [show 2 * a = (a + b) - Nat.dist a b by unfold Nat.dist; omega]
      exact Nat.dvd_sub hs hd
    · rw [show 2 * a = a + b + Nat.dist a b by unfold Nat.dist; omega]
      exact Nat.dvd_add hs hd
  obtain ⟨hs, hd⟩ := Nat.gcd_dvd (x + y) (Nat.dist x y)
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (twice_left hs hd) (twice_left (a := y) (b := x)
    (by rwa [Nat.add_comm y x]) (by rwa [Nat.dist_comm y x]))

private theorem height_mul_gcd_le {x y : ℕ} (hx : 0 < x) :
    height x y * (x+y).gcd (Nat.dist x y) ≤ 2 * (x + y) := by
  have hg := Nat.gcd_pos_of_pos_left y hx
  calc
    _ ≤ height x y * (2 * x.gcd y) := Nat.mul_le_mul_left _
      (Nat.le_of_dvd (by positivity) (gcd_sum_dist_dvd x y))
    _ = 2 * max x y := by
      rw [mul_left_comm, height, ← Nat.mul_max_mul_right,
        Nat.div_mul_cancel (Nat.gcd_dvd_left x y), Nat.div_mul_cancel (Nat.gcd_dvd_right x y)]
    _ ≤ 2 * (x + y) := Nat.mul_le_mul_left _ (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

theorem delta_neg_lower {S : Finset ℕ} {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y)
    (hS : ∀ p ∈ S, Nat.Prime p) (hsmooth : (x+y).primeFactors ⊆ S) :
    Real.log (height x y : ℝ) - Real.log 2 ≤ ∑ p ∈ S, max 0 (-delta p x y) := by
  let n := x + y
  let d := Nat.dist x y
  let q := n.gcd d
  have hn : 0 < n := add_pos hx hy
  have hd : 0 < d := Nat.dist_pos_of_ne hxy
  have hq : 0 < q := Nat.gcd_pos_of_pos_left d hn
  have hh : 0 < height x y := (Nat.div_pos (Nat.le_of_dvd hx (Nat.gcd_dvd_left x y))
    (Nat.gcd_pos_of_pos_left y hx)).trans_le (le_max_left _ _)
  have hlog : Real.log ((height x y : ℝ) * (q : ℝ)) ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_le_log (by positivity) (by exact_mod_cast height_mul_gcd_le (y := y) hx)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)] at hlog
  have hqs : q.primeFactors ⊆ S := (Nat.primeFactors_mono (Nat.gcd_dvd_left n d) hn.ne').trans hsmooth
  calc
    _ ≤ Real.log n - Real.log q := by linarith only [hlog]
    _ = ∑ p ∈ S, ((n.factorization p : ℝ) * Real.log p - (q.factorization p : ℝ) * Real.log p) := by
      rw [Finset.sum_sub_distrib, sum_factorization_log_eq hsmooth, sum_factorization_log_eq hqs]
    _ = _ := Finset.sum_congr rfl fun p hp => (neg_part_delta (hS p hp) hn.ne' hd.ne').symm

end Erdos126
