import Submission.Base

/-! ## Prime-factor logarithms for reduced sums and differences -/

namespace Erdos126

private theorem rs_support {A : Finset ℕ} {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    (rs a b).primeFactors ⊆ primes A := by
  unfold rs rn primes
  rw [Nat.gcd_comm b a]
  apply Nat.primeFactors_mono
  · apply dvd_trans (b := a + b)
    · refine ⟨Nat.gcd a b, ?_⟩
      rw [Nat.add_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left a b),
          Nat.div_mul_cancel (Nat.gcd_dvd_right a b)]
    · apply Finset.dvd_prod_of_mem (fun z : ℕ × ℕ => z.1 + z.2) (a := (a,b))
      exact Finset.mem_offDiag.mpr ⟨ha,hb,hab⟩
  · apply Finset.prod_ne_zero_iff.mpr
    rintro ⟨x,y⟩ hz
    have hxy : x ≠ y := (Finset.mem_offDiag.mp hz).2.2
    change x + y ≠ 0
    omega

private theorem log_full (x : ℕ) (S : Finset ℕ) (hS : x.primeFactors ⊆ S) :
    Real.log x = ∑ p ∈ S, (x.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  change ∑ p ∈ x.factorization.support, ((x.factorization p : ℝ) * _) = _
  apply Finset.sum_subset hS
  intro p _ hp
  change p ∉ x.factorization.support at hp
  simp only [Finsupp.notMem_support_iff.mp hp, Nat.cast_zero, zero_mul]

private theorem log_part_le (x : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, (x.factorization p : ℝ) * Real.log p ≤ Real.log x := by
  rw [log_full x (S ∪ x.primeFactors) Finset.subset_union_right]
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
  intro p _ _
  positivity

theorem log_rs_eq {A : Finset ℕ} {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    Real.log (rs a b) = ∑ p ∈ primes A, ((rs a b).factorization p : ℝ) * Real.log p :=
  log_full _ _ (rs_support ha hb hab)

private theorem factorization_le_log_of_le {x M p : ℕ} (hp : p.Prime) (hx : 0 < x) (hM : x ≤ M) :
    x.factorization p ≤ Nat.log p M :=
  Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd hx (Nat.ordProj_dvd x p)).trans hM)

private theorem rd_le_rs' (a b : ℕ) : rd a b ≤ rs a b := by
  simp only [rd, rs, Nat.dist]
  omega

theorem exponent_le {a b M p : ℕ} (hp : p.Prime) (hpos : 0 < rs a b) (hm : ht a b ≤ M) :
    (rs a b).factorization p ≤ Nat.log p (2*M) :=
  factorization_le_log_of_le hp hpos ((rs_le_twice_ht a b).trans (Nat.mul_le_mul_left 2 hm))

private theorem rd_pos' {a b : ℕ} (hab : a ≠ b) : 0 < rd a b := by
  apply Nat.dist_pos_of_ne
  intro heq
  unfold rn at heq
  rw [Nat.gcd_comm b a] at heq
  apply hab
  simpa only [Nat.div_mul_cancel (Nat.gcd_dvd_left a b), Nat.div_mul_cancel (Nat.gcd_dvd_right a b)] using congrArg (· * a.gcd b) heq

private theorem count_powers {x p L : ℕ} (hp : p.Prime) (hx : 0 < x) (hL : x.factorization p ≤ L) :
    ∑ i ∈ Finset.range L, (if p ^ (i+1) ∣ x then (1:ℝ) else 0) = (x.factorization p : ℝ) := by
  have h : (Finset.range L).filter (fun i => p ^ (i+1) ∣ x) = Finset.range (x.factorization p) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, hp.pow_dvd_iff_le_factorization hx.ne']
    omega
  rw [← Finset.sum_filter, h]
  simp

/-- Off the diagonal the total weighted kernel is at most `log rd - log rs`: all
prime factors of the reduced sum occur, while some for the difference may be absent. -/
theorem off_energy {A : Finset ℕ} {M a b : ℕ} (ha : a ∈ A) (hb : b ∈ A)
    (hab : a ≠ b) (hm : ht a b ≤ M) :
    (∑ p ∈ primes A, ∑ i ∈ Finset.range (Nat.log p (2*M)), ker p (i+1) a b * Real.log p) ≤ 0 := by
  have hrd := rd_pos' hab
  have hdr := rd_le_rs' a b
  have hrs := hrd.trans_le hdr
  have hM : rd a b ≤ 2*M := hdr.trans ((rs_le_twice_ht a b).trans (Nat.mul_le_mul_left 2 hm))
  have hsum (p : ℕ) (hp : p ∈ primes A) :
      ∑ i ∈ Finset.range (Nat.log p (2*M)), ker p (i+1) a b * Real.log p =
      ((rd a b).factorization p : ℝ) * Real.log p - ((rs a b).factorization p : ℝ) * Real.log p := by
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    simp only [ker, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [count_powers hp' hrd (factorization_le_log_of_le hp' hrd hM),
        count_powers hp' hrs (exponent_le hp' hrs hm)]
  rw [Finset.sum_congr rfl hsum, Finset.sum_sub_distrib, sub_nonpos, ← log_rs_eq ha hb hab]
  exact (log_part_le _ _).trans (Real.log_le_log (Nat.cast_pos.mpr hrd) (Nat.cast_le.mpr hdr))

end Erdos126
