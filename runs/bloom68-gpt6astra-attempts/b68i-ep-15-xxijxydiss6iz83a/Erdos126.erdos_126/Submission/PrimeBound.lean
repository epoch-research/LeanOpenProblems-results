import Submission.PrimeKernels
import Submission.KernelBound
import Submission.LogKernel
import Submission.PrimeLogHelpers

/-!
# A universal cubic bound in terms of prime support

The local prime kernels, weighted by `log p`, form a signed positive family.
Its signed off-diagonal entries are strictly negative by comparing the
logarithms of a difference and a sum. Its cancellation kernel differs from
`log (a i + a j)` by a positive semidefinite baseline and a nonnegative diagonal
correction. The logarithmic three-point inequality therefore supplies the
midpoint hypothesis of the cubic kernel bound.
-/

open scoped BigOperators

namespace Erdos126Kernel

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The family of local prime kernels, weighted by the logarithm of the prime. -/
def primeFamily (a : ι → ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : Family ι S where
  K := fun p i j => Real.log (p.val : ℝ) * primeKernel a p.val i j
  bit := fun p i => BasicBounds.primeBit p.val (a i)
  nonneg := fun p i j => mul_nonneg
    (Real.log_nonneg (by exact_mod_cast (hS p.val p.property).one_lt.le))
    (primeKernel_nonneg a p.val i j)
  symm := fun p i j => congrArg (Real.log (p.val : ℝ) * ·) (primeKernel_symm a p.val i j)
  psd := by
    intro p x
    rw [PrimeLog.quad_mul]
    exact mul_nonneg
      (Real.log_nonneg (by exact_mod_cast (hS p.val p.property).one_lt.le))
      (primeKernel_psd a p.val x)
  diag_control := by
    intro p i
    rcases primeKernel_diag_control a p.val i with h | ⟨j, hbit, heq⟩
    · exact Or.inl (by rw [h, mul_zero])
    · exact Or.inr ⟨j, hbit, congrArg (Real.log (p.val : ℝ) * ·) heq⟩

/-- The weighted valuation baseline, before the missing diagonal is restored. -/
def primeBaseline (a : ι → ℕ) (S : Finset ℕ) (i j : ι) : ℝ :=
  ∑ p ∈ S, Real.log (p : ℝ) * (PrimeArithmetic.baseline p (a i) (a j) : ℝ)

/-- The weighted baseline is positive semidefinite. -/
theorem primeBaseline_psd (a : ι → ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (x : ι → ℝ) :
    0 ≤ quad (primeBaseline a S) x := by
  unfold primeBaseline
  rw [PrimeTree.quad_sum]
  apply Finset.sum_nonneg
  intro p hp
  rw [PrimeLog.quad_mul]
  exact mul_nonneg (Real.log_nonneg (by exact_mod_cast (hS p hp).one_lt.le))
    (PrimeLog.baseline_psd a p x)

/-- The exact cancellation identity summed over the chosen prime support. -/
theorem primeFamily_C_eq (a : ι → ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (ha : ∀ i, 0 < a i) (i j : ι) :
    (primeFamily a S hS).C i j =
      PrimeLog.factorLog S (a i + a j) - primeBaseline a S i j := by
  unfold Family.C Family.H Family.G
  change ((∑ p : S, Real.log (p.val : ℝ) * primeKernel a p.val i j) -
    ∑ p : S, sign (BasicBounds.primeBit p.val (a i)) *
      (Real.log (p.val : ℝ) * primeKernel a p.val i j) *
      sign (BasicBounds.primeBit p.val (a j))) / 2 = _
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  calc
    _ = ∑ p : S, Real.log (p.val : ℝ) *
        (((a i + a j).factorization p.val : ℝ) -
          (PrimeArithmetic.baseline p.val (a i) (a j) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro p hp
      calc
        _ = Real.log (p.val : ℝ) *
            ((primeKernel a p.val i j -
              sign (BasicBounds.primeBit p.val (a i)) * primeKernel a p.val i j *
                sign (BasicBounds.primeBit p.val (a j))) / 2) := by ring
        _ = _ := by rw [primeKernel_cancellation_baseline a p.val (hS p.val p.property) ha]
    _ = _ := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      exact congrArg₂ (fun x y : ℝ => x - y)
        (Finset.sum_coe_sort S (fun p => Real.log (p : ℝ) *
          ((a i + a j).factorization p : ℝ)))
        (Finset.sum_coe_sort S (fun p => Real.log (p : ℝ) *
          (PrimeArithmetic.baseline p (a i) (a j) : ℝ)))

/-- The signed family has strictly negative off-diagonal entries. -/
theorem primeFamily_G_lt_zero (a : ι → ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (ha : ∀ i, 0 < a i) (hinj : Function.Injective a)
    (hsupport : ∀ i j, i ≠ j → (a i + a j).primeFactors ⊆ S)
    (i j : ι) (hij : i ≠ j) : (primeFamily a S hS).G i j < 0 := by
  have hne : a i ≠ a j := fun h => hij (hinj h)
  have hdpos : 0 < Nat.dist (a i) (a j) := Nat.dist_pos_of_ne hne
  have hdlt : Nat.dist (a i) (a j) < a i + a j := by
    have hi := ha i
    have hj := ha j
    unfold Nat.dist
    omega
  have hlog : Real.log (Nat.dist (a i) (a j) : ℝ) <
      Real.log ((a i + a j : ℕ) : ℝ) :=
    Real.log_lt_log (by exact_mod_cast hdpos) (by exact_mod_cast hdlt)
  calc
    _ ≤ ∑ p : S, Real.log (p.val : ℝ) *
        (((Nat.dist (a i) (a j)).factorization p.val : ℝ) -
          ((a i + a j).factorization p.val : ℝ)) := by
      unfold Family.G
      apply Finset.sum_le_sum
      intro p hp
      change sign (BasicBounds.primeBit p.val (a i)) *
        (Real.log (p.val : ℝ) * primeKernel a p.val i j) *
          sign (BasicBounds.primeBit p.val (a j)) ≤ _
      calc
        _ = Real.log (p.val : ℝ) *
            (sign (BasicBounds.primeBit p.val (a i)) * primeKernel a p.val i j *
              sign (BasicBounds.primeBit p.val (a j))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (primeKernel_signed_le a p.val (hS p.val p.property) ha hinj i j hij)
          (Real.log_nonneg (by exact_mod_cast (hS p.val p.property).one_lt.le))
    _ = PrimeLog.factorLog S (Nat.dist (a i) (a j)) -
        PrimeLog.factorLog S (a i + a j) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      exact congrArg₂ (fun x y : ℝ => x - y)
        (Finset.sum_coe_sort S (fun p => Real.log (p : ℝ) *
          ((Nat.dist (a i) (a j)).factorization p : ℝ)))
        (Finset.sum_coe_sort S (fun p => Real.log (p : ℝ) *
          ((a i + a j).factorization p : ℝ)))
    _ ≤ Real.log (Nat.dist (a i) (a j) : ℝ) - Real.log ((a i + a j : ℕ) : ℝ) := by
      rw [PrimeLog.log_eq_factorLog S (a i + a j) (hsupport i j hij)]
      exact sub_le_sub_right (PrimeLog.factorLog_le_log S _) _
    _ < 0 := sub_neg.mpr hlog

/-- Restore any prime factors of the diagonal sums that lie outside `S`. -/
def primeRemainder (a : ι → ℕ) (S : Finset ℕ) (i j : ι) : ℝ := by
  classical
  exact primeBaseline a S i j + if i = j then
    Real.log ((a i + a i : ℕ) : ℝ) - PrimeLog.factorLog S (a i + a i) else 0

/-- The logarithmic remainder is positive semidefinite. -/
theorem primeRemainder_psd (a : ι → ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (x : ι → ℝ) :
    0 ≤ quad (primeRemainder a S) x := by
  classical
  unfold primeRemainder
  rw [PrimeLog.quad_add]
  apply add_nonneg (primeBaseline_psd a S hS x)
  exact PrimeLog.diagonal_psd _
    (fun i => sub_nonneg.mpr (PrimeLog.factorLog_le_log S (a i + a i))) x

/-- Decomposition of the logarithmic sum kernel, including its diagonal. -/
theorem primeFamily_log_decomp (a : ι → ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (ha : ∀ i, 0 < a i)
    (hsupport : ∀ i j, i ≠ j → (a i + a j).primeFactors ⊆ S)
    (i j : ι) : Real.log ((a i + a j : ℕ) : ℝ) =
      (primeFamily a S hS).C i j + primeRemainder a S i j := by
  classical
  by_cases hij : i = j
  · subst j
    have hc := primeFamily_C_eq a S hS ha i i
    rw [Family.C_diag] at hc ⊢
    simp only [primeRemainder, if_true]
    linarith only [hc]
  · rw [primeFamily_C_eq a S hS ha]
    simp only [primeRemainder, if_neg hij, add_zero]
    rw [PrimeLog.log_eq_factorLog S (a i + a j) (hsupport i j hij)]
    ring

/-- Distinct positive integers with at least two indices satisfy the cubic
bound without an additive error term. -/
theorem card_le_cubic_primeFactors_indexed_of_one_lt (a : ι → ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (ha : ∀ i, 0 < a i) (hinj : Function.Injective a)
    (hsupport : ∀ i j, i ≠ j → (a i + a j).primeFactors ⊆ S)
    (hcard : 1 < Fintype.card ι) : Fintype.card ι ≤ 32 * S.card ^ 3 := by
  let D := primeFamily a S hS
  have hG (i j : ι) (hij : i ≠ j) : D.G i j < 0 :=
    primeFamily_G_lt_zero a S hS ha hinj hsupport i j hij
  have hmid : ∀ i j k, D.C j k ≤ 2 * (D.C i j + D.C i k) :=
    LogKernel.midpoint_le_of_log_add_psd_nat a ha D.C (primeRemainder a S)
      D.C_symm D.C_diag (primeRemainder_psd a S hS)
      (primeFamily_log_decomp a S hS ha hsupport)
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp hcard
  have hpos : ∃ i j, 0 < D.C i j := by
    refine ⟨i, j, ?_⟩
    have hneg := hG i j hij
    have hnonneg := D.H_nonneg i j
    unfold Family.C
    linarith only [hneg, hnonneg]
  simpa only [Fintype.card_coe] using
    D.card_le_32_mul_card_cube_nat (fun i j hij => (hG i j hij).le) hmid hpos

/-- The finite indexed positive bound, also covering empty and singleton types. -/
theorem card_le_cubic_primeFactors_indexed (a : ι → ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (ha : ∀ i, 0 < a i) (hinj : Function.Injective a)
    (hsupport : ∀ i j, i ≠ j → (a i + a j).primeFactors ⊆ S) :
    Fintype.card ι ≤ 32 * S.card ^ 3 + 1 := by
  by_cases hcard : 1 < Fintype.card ι
  · have h := card_le_cubic_primeFactors_indexed_of_one_lt a S hS ha hinj hsupport hcard
    omega
  · omega

/-- A positive finite set whose distinct pair sums are supported on `S` has
cardinality at most `32 * S.card ^ 3 + 1`. -/
theorem card_le_cubic_of_primeFactors_subset {A S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hpos : ∀ a ∈ A, 0 < a)
    (hsupport : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S) :
    A.card ≤ 32 * S.card ^ 3 + 1 := by
  have hbound := card_le_cubic_primeFactors_indexed (fun a : A => a.val) S hS
    (fun a => hpos a.val a.property) Subtype.val_injective
    (fun a b hab => hsupport a.val a.property b.val b.property
      (fun h => hab (Subtype.ext h)))
  simpa only [Fintype.card_coe] using hbound

/-- The positive finite-set bound in terms of the actual prime support. -/
theorem card_le_cubic_primeSupport_of_pos (A : Finset ℕ)
    (hpos : ∀ a ∈ A, 0 < a) :
    A.card ≤ 32 * (∏ ab ∈ A.offDiag, (ab.1 + ab.2)).primeFactors.card ^ 3 + 1 := by
  change A.card ≤ 32 * (BasicBounds.primeSupport A).card ^ 3 + 1
  exact card_le_cubic_of_primeFactors_subset
    (fun p hp => Nat.prime_of_mem_primeFactors hp) hpos
    (fun a ha b hb hab => BasicBounds.primeFactors_add_subset_primeSupport ha hb hab)

/-- **Universal cubic prime-support bound.** Removing zero costs at most one
additional element; empty and singleton positive sets are covered by the other
additive unit. The prime support always belongs to the original set. -/
theorem card_le_cubic_primeSupport (A : Finset ℕ) :
    A.card ≤ 32 * (∏ ab ∈ A.offDiag, (ab.1 + ab.2)).primeFactors.card ^ 3 + 2 := by
  change A.card ≤ 32 * (BasicBounds.primeSupport A).card ^ 3 + 2
  have hbound : (A.erase 0).card ≤ 32 * (BasicBounds.primeSupport A).card ^ 3 + 1 := by
    apply card_le_cubic_of_primeFactors_subset
    · intro p hp
      exact Nat.prime_of_mem_primeFactors hp
    · intro a ha
      exact Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1
    · intro a ha b hb hab
      exact BasicBounds.primeFactors_add_subset_primeSupport
        (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab
  have hcard : A.card ≤ (A.erase 0).card + 1 := by
    by_cases hzero : 0 ∈ A
    · exact (Finset.card_erase_add_one hzero).ge
    · rw [Finset.erase_eq_of_notMem hzero]
      omega
  omega

end
end Erdos126Kernel
