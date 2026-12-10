import Submission.Defs

/-! Summing local masses over the primes of reduced pair sums. -/
namespace Erdos126

theorem sum_mass_eq {m : ℕ} {S : Finset ℕ} (hS : m.primeFactors ⊆ S) :
    ∑ p ∈ S, mass p m = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization m]
  change _ = ∑ p ∈ m.primeFactors, mass p m
  symm
  refine Finset.sum_subset hS fun p _ hp => ?_
  have hz : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
  simp [mass, hz]

private theorem sum_mass_le_log (m : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, mass p m ≤ Real.log m := by
  calc
    ∑ p ∈ S, mass p m ≤ ∑ p ∈ S ∪ m.primeFactors, mass p m := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      intro p _ _
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
    _ = Real.log m := sum_mass_eq Finset.subset_union_right

theorem gap_sum_nonneg {x y : ℕ} {S : Finset ℕ} (hx : 0 < x) (hy : 0 < y)
    (hne : x ≠ y) (hS : (rs x y).primeFactors ⊆ S) : 0 ≤ ∑ p ∈ S, gap p x y := by
  have hd : 0 < rd x y := by
    apply Nat.dist_pos_of_ne
    intro heq
    apply hne
    simpa only [Nat.div_mul_cancel (Nat.gcd_dvd_left x y),
      Nat.div_mul_cancel (Nat.gcd_dvd_right x y)] using congrArg (· * x.gcd y) heq
  have hlt : rd x y < rs x y := by
    have hu := Nat.div_gcd_pos_of_pos_left y hx
    have hv := Nat.div_gcd_pos_of_pos_right x hy
    unfold rd rs Nat.dist
    omega
  simp only [gap, Finset.sum_sub_distrib, sum_mass_eq hS, sub_nonneg]
  exact (sum_mass_le_log (rd x y) S).trans
    (Real.log_le_log (Nat.cast_pos.mpr hd) (Nat.cast_le.mpr hlt.le))

theorem rs_support_of_mem {A : Finset ℕ} {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A)
    (hne : x ≠ y) :
    (rs x y).primeFactors ⊆ (∏ z ∈ A.offDiag, (z.1 + z.2)).primeFactors := by
  apply Nat.primeFactors_mono
  · have hsum : rs x y ∣ x + y := by
      refine ⟨x.gcd y, ?_⟩
      rw [rs, add_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left x y),
        Nat.div_mul_cancel (Nat.gcd_dvd_right x y)]
    have hxy : (x, y) ∈ A.offDiag := Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩
    exact hsum.trans (Finset.dvd_prod_of_mem (fun z : ℕ × ℕ => z.1 + z.2) hxy)
  · refine Finset.prod_ne_zero_iff.mpr fun z hz => ?_
    have hne' := (Finset.mem_offDiag.mp hz).2.2
    omega

end Erdos126
