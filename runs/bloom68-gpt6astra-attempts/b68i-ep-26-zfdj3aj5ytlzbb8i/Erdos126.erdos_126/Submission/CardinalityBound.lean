import Submission.Extremal
import Submission.ValuationKernel
import Submission.LogArithmetic
import Submission.Asymptotic

/-!
# A polynomial cardinality bound for sets with smooth pair sums

The prime-adic kernels are positive semidefinite after completing their diagonals. Their
signed sum has nonpositive off-diagonal entries. A maximal gcd-normalized pair logarithm
provides the two anchors in the abstract kernel bound. Consequently a set whose distinct
pair sums use `r` primes has cardinality at most `128 * (r + 1)^4 + 3`, including a possible
zero. This polynomial estimate implies the asserted superlogarithmic growth.
-/

namespace Erdos126

/-- A polynomial bound for a positive set whose pair sums are supported on a given prime set. -/
theorem card_le_quartic_of_pair_sums
    (A S : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a)
    (hprime : ∀ p ∈ S, p.Prime)
    (hsupport : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S) :
    A.card ≤ 128 * (S.card + 1) ^ 4 + 2 := by
  classical
  by_cases hsmall : A.card ≤ 1
  · omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  have hnonempty : A.offDiag.Nonempty :=
    ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩
  obtain ⟨q, hq, hqmax⟩ :=
    Finset.exists_max_image A.offDiag (fun q => pairLog q.1 q.2) hnonempty
  obtain ⟨hqa, hqb, hqab⟩ := Finset.mem_offDiag.mp hq
  let M : ℝ := pairLog q.1 q.2
  have hM : 0 < M := pairLog_pos (hpos q.1 hqa) (hpos q.2 hqb)
  have hne (i j : A) (hij : i ≠ j) : (i : ℕ) ≠ (j : ℕ) :=
    fun h => hij (Subtype.ext h)
  have hmax (i j : A) (hij : i ≠ j) : pairLog i j ≤ M :=
    hqmax ((i : ℕ), (j : ℕ))
      (Finset.mem_offDiag.mpr ⟨i.property, j.property, hne i j hij⟩)
  let d (p : S) : ValuationKernelData (p : ℕ) (fun i : A => (i : ℕ)) M :=
    Classical.choice (valuationKernelData_nonempty (fun i : A => (i : ℕ))
      Subtype.val_injective (fun i => hpos i i.property) p (hprime p p.property)
      M hM.le (fun i j hij =>
        (abs_pairValuationLog_le_pairLog (hprime p p.property)
          (hpos i i.property) (hpos j j.property) (hne i j hij)).trans (hmax i j hij)))
  have hKsum (i j : A) (hij : i ≠ j) :
      (∑ p : S, (d p).K i j) = ∑ p ∈ S, pairValuationLog p i j := by
    calc
      (∑ p : S, (d p).K i j) = ∑ p : S, pairValuationLog p i j :=
        Finset.sum_congr rfl (fun p _ => (d p).K_offdiag i j hij)
      _ = ∑ p ∈ S, pairValuationLog p i j :=
        Finset.sum_coe_sort S (fun p : ℕ => pairValuationLog p (i : ℕ) (j : ℕ))
  have hHsum (i j : A) (hij : i ≠ j) :
      (∑ p : S, (d p).H i j) = ∑ p ∈ S, |pairValuationLog p i j| := by
    calc
      (∑ p : S, (d p).H i j) = ∑ p : S, |pairValuationLog p i j| :=
        Finset.sum_congr rfl (fun p _ => (d p).H_offdiag i j hij)
      _ = ∑ p ∈ S, |pairValuationLog p i j| :=
        Finset.sum_coe_sort S (fun p : ℕ => |pairValuationLog p (i : ℕ) (j : ℕ)|)
  have hoff (i j : A) (hij : i ≠ j) : (∑ p : S, (d p).K i j) ≤ 0 := by
    rw [hKsum i j hij]
    exact pairValuationLog_sum_nonpos hprime
      (hsupport i i.property j j.property (hne i j hij))
      (hpos i i.property) (hpos j j.property) (hne i j hij)
  have hlogH (i j : A) (hij : i ≠ j) :
      pairLog i j ≤ 2 * ∑ p : S, (d p).H i j := by
    rw [hHsum i j hij]
    exact pairLog_le_two_sum_abs_pairValuationLog hprime
      (hsupport i i.property j j.property (hne i j hij))
      (hpos i i.property) (hpos j j.property) (hne i j hij)
  let x : A := ⟨q.1, hqa⟩
  let y : A := ⟨q.2, hqb⟩
  have hxy : x ≠ y := fun h => hqab (congrArg Subtype.val h)
  have hanchor (z : A) (hzx : z ≠ x) (hzy : z ≠ y) :
      M / 4 ≤ (∑ p : S, (d p).H x z) + (∑ p : S, (d p).H y z) := by
    have hx := hlogH x z (Ne.symm hzx)
    have hy := hlogH y z (Ne.symm hzy)
    have ht : M ≤ pairLog x z + pairLog y z :=
      pairLog_triangle (hpos q.1 hqa) (hpos q.2 hqb) (hpos z z.property)
    linarith
  have hbound := kernel_sum_card_bound
    (fun p : S => (d p).K) (fun p : S => (d p).H) (fun p : S => (d p).s)
    M hM (fun p => (d p).K_psd) (fun p => (d p).sign_cases)
    (fun p => (d p).H_eq_switch) hoff (fun p => (d p).K_diag_le)
    (fun p => (d p).H_symm) (fun p => (d p).H_nonneg) x y hxy hanchor
  simpa only [Fintype.card_coe] using hbound

/-- Apply the polynomial bound to the prime support of the off-diagonal product. -/
theorem card_le_quartic_sumPrimeCount_of_pos
    (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a) :
    A.card ≤ 128 * (sumPrimeCount A + 1) ^ 4 + 2 := by
  unfold sumPrimeCount
  refine card_le_quartic_of_pair_sums A
    ((∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors) hpos ?_ ?_
  · intro p hp
    exact (Nat.mem_primeFactors.mp hp).1
  · intro a ha b hb hab
    have hdvd : a + b ∣ ∏ ⟨x, y⟩ ∈ A.offDiag, (x + y) :=
      Finset.dvd_prod_of_mem (fun z : ℕ × ℕ => z.1 + z.2)
        (show (a, b) ∈ A.offDiag from Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩)
    exact Nat.primeFactors_mono hdvd (product_ne_zero A)

/-- The full natural-number version, allowing the additional element zero. -/
theorem card_le_quartic_sumPrimeCount (A : Finset ℕ) :
    A.card ≤ 128 * (sumPrimeCount A + 1) ^ 4 + 3 := by
  have hpos := card_le_quartic_sumPrimeCount_of_pos (A.erase 0) (by
    intro a ha
    exact Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1)
  have hmono := sumPrimeCount_mono (Finset.erase_subset 0 A)
  have hpow := Nat.pow_le_pow_left (Nat.add_le_add_right hmono 1) 4
  have hmul := Nat.mul_le_mul_left 128 hpow
  have hcard : A.card ≤ (A.erase 0).card + 1 := by
    by_cases hz : 0 ∈ A
    · exact le_of_eq (Finset.card_erase_add_one hz).symm
    · rw [Finset.erase_eq_of_notMem hz]
      omega
  omega

/-- The attained minimum satisfies the same polynomial relation to the input cardinality. -/
theorem minSumPrimeCount_quartic_bound (n : ℕ) :
    n ≤ 128 * (minSumPrimeCount n + 1) ^ 4 + 3 := by
  obtain ⟨A, hA, hc⟩ := minSumPrimeCount_attained n
  simpa only [hA, hc] using card_le_quartic_sumPrimeCount A

/-- The canonical extremal prime-factor count grows faster than the logarithm. -/
theorem minSumPrimeCount_tendsto_div_log :
    Filter.Tendsto (fun n => (minSumPrimeCount n : ℝ) / Real.log n)
      Filter.atTop Filter.atTop :=
  tendsto_div_log_atTop_of_quartic_bound minSumPrimeCount minSumPrimeCount_quartic_bound

end Erdos126
