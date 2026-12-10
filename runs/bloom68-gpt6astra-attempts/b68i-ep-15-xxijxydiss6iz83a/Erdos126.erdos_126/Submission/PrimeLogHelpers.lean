import Submission.PrimeKernels
import Submission.KernelBound

/-!
# Logarithmic prime sums and positive baseline kernels

Finite logarithmic factorization sums are bounded by the full logarithm. The
minimum-valuation and equal-valuation kernels are positive semidefinite, by
explicit finite Gram representations. These are the remainders needed to pass
from the local prime kernels to the logarithmic sum kernel.
-/

open scoped BigOperators

namespace Erdos126Kernel.PrimeLog

noncomputable section

/-- The part of a natural number's logarithm contributed by a finite set. -/
def factorLog (S : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ S, Real.log (p : ℝ) * (n.factorization p : ℝ)

/-- A set containing every prime factor gives the full logarithm. -/
theorem log_eq_factorLog (S : Finset ℕ) (n : ℕ)
    (h : n.primeFactors ⊆ S) : Real.log (n : ℝ) = factorLog S n := by
  unfold factorLog
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  simp_rw [mul_comm]
  apply Finset.sum_subset h
  intro p hp hpn
  have hv : n.factorization p = 0 :=
    Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hpn)
  simp [hv]

/-- Omitting prime factors can only decrease the logarithmic sum. -/
theorem factorLog_le_log (S : Finset ℕ) (n : ℕ) :
    factorLog S n ≤ Real.log (n : ℝ) := by
  rw [log_eq_factorLog (S ∪ n.primeFactors) n Finset.subset_union_right]
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
  intro p hp hpS
  have hpprime : p.Prime :=
    Nat.prime_of_mem_primeFactors ((Finset.mem_union.mp hp).resolve_left hpS)
  exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hpprime.one_lt.le))
    (Nat.cast_nonneg _)

variable {ι : Type*} [Fintype ι]

/-- Scaling a kernel scales its quadratic form. -/
theorem quad_mul (w : ℝ) (M : ι → ι → ℝ) (x : ι → ℝ) :
    quad (fun i j => w * M i j) x = w * quad M x := by
  unfold quad
  simp_rw [show ∀ i j, x i * (w * M i j) * x j =
    w * (x i * M i j * x j) by intros; ring]
  simp only [Finset.mul_sum]

/-- Quadratic forms are additive in their kernels. -/
theorem quad_add (M N : ι → ι → ℝ) (x : ι → ℝ) :
    quad (fun i j => M i j + N i j) x = quad M x + quad N x := by
  simp only [quad, mul_add, add_mul, Finset.sum_add_distrib]

open Classical in
/-- A nonnegative diagonal kernel is positive semidefinite. -/
theorem diagonal_psd (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (x : ι → ℝ) :
    0 ≤ quad (fun i j => if i = j then r i else 0) x := by
  simp only [quad, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  apply Finset.sum_nonneg
  intro i hi
  nlinarith only [mul_nonneg (hr i) (sq_nonneg (x i))]

/-- The minimum kernel is the Gram kernel of initial segments of `ℕ`. -/
theorem min_psd (v : ι → ℕ) (x : ι → ℝ) :
    0 ≤ quad (fun i j => (min (v i) (v j) : ℝ)) x := by
  classical
  let N := Finset.univ.sup v
  let u : ℕ → ι → ℝ := fun k i => if k < v i then 1 else 0
  have hgram (i j : ι) : (min (v i) (v j) : ℝ) =
      ∑ k ∈ Finset.range N, u k i * u k j := by
    have hmN : min (v i) (v j) ≤ N :=
      (min_le_left _ _).trans (Finset.le_sup (Finset.mem_univ i))
    have hu (k : ℕ) : u k i * u k j =
        if k < min (v i) (v j) then (1 : ℝ) else 0 := by
      dsimp [u]
      by_cases hi : k < v i <;> by_cases hj : k < v j <;>
        simp [hi, hj]
    have hfilter : {k ∈ Finset.range N | k < min (v i) (v j)} =
        Finset.range (min (v i) (v j)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    simp_rw [hu]
    rw [Finset.sum_boole, hfilter, Finset.card_range]
    exact_mod_cast (Nat.cast_min (α := ℝ) (v i) (v j)).symm
  have heq : (fun i j => (min (v i) (v j) : ℝ)) =
      fun i j => ∑ k ∈ Finset.range N, u k i * u k j := by
    funext i j
    exact hgram i j
  rw [heq, PrimeTree.quad_gram]
  exact Finset.sum_nonneg fun k hk => sq_nonneg _

/-- The equality kernel is the Gram kernel of the fibers of any map. -/
theorem equality_psd {β : Type*} [DecidableEq β] (v : ι → β) (x : ι → ℝ) :
    0 ≤ quad (fun i j => if v i = v j then 1 else 0) x := by
  classical
  let u : β → ι → ℝ := fun b i => if v i = b then 1 else 0
  have hgram (i j : ι) : (if v i = v j then (1 : ℝ) else 0) =
      ∑ b ∈ Finset.univ.image v, u b i * u b j := by
    rw [Finset.sum_eq_single (v i)]
    · by_cases h : v i = v j <;> simp [u, h, eq_comm]
    · intro b hb hbi
      simp [u, Ne.symm hbi]
    · simp
  have heq : (fun i j => if v i = v j then (1 : ℝ) else 0) =
      fun i j => ∑ b ∈ Finset.univ.image v, u b i * u b j := by
    funext i j
    exact hgram i j
  rw [heq, PrimeTree.quad_gram]
  exact Finset.sum_nonneg fun b hb => sq_nonneg _

/-- The baseline removed by a local prime kernel is positive semidefinite. -/
theorem baseline_psd (a : ι → ℕ) (p : ℕ) (x : ι → ℝ) :
    0 ≤ quad (fun i j => (PrimeArithmetic.baseline p (a i) (a j) : ℝ)) x := by
  classical
  by_cases hp : p = 2
  · have heq : (fun i j => (PrimeArithmetic.baseline p (a i) (a j) : ℝ)) =
        fun i j => (min ((a i).factorization p) ((a j).factorization p) : ℝ) +
          if (a i).factorization p = (a j).factorization p then 1 else 0 := by
      funext i j
      simp [PrimeArithmetic.baseline, hp]
    rw [heq, quad_add]
    exact add_nonneg (min_psd (fun i => (a i).factorization p) x)
      (equality_psd (fun i => (a i).factorization p) x)
  · simpa [PrimeArithmetic.baseline, hp] using
      min_psd (fun i => (a i).factorization p) x

end
end Erdos126Kernel.PrimeLog
