import Submission.UltraPSD
import Submission.KernelBounds
import Submission.LogKernel
import Submission.PrimeKernel

/-!
# Arithmetic bridge for kernels of prime factors of pairwise sums

The local prime kernels are weighted by `log p`.  Factorization gives exact
logarithmic sums when all prime factors are present, and an upper bound without
that hypothesis.  The valuation baselines are PSD; the only discrepancy between
the logarithmic sum kernel and the sum of local kernels is a nonnegative diagonal.
-/

namespace SumPrime

open scoped BigOperators

/-- A partial prime-factor logarithm sum never exceeds the full logarithm.
The statement also holds at zero with the standard values of the logarithm and
natural-number valuation. -/
theorem prime_log_sum_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (m : ℕ) :
    (∑ p ∈ S, Real.log (p : ℝ) * (padicValNat p m : ℝ)) ≤ Real.log (m : ℝ) := by
  classical
  have hzero (p : ℕ) (hp : p ∉ m.primeFactors) : m.factorization p = 0 :=
    Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hp)
  calc
    (∑ p ∈ S, Real.log (p : ℝ) * (padicValNat p m : ℝ)) =
        ∑ p ∈ S, Real.log (p : ℝ) * (m.factorization p : ℝ) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Nat.factorization_def m (hS p hp)]
    _ = ∑ p ∈ S ∩ m.primeFactors, Real.log (p : ℝ) * (m.factorization p : ℝ) := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro p hpS hp
      have hp' : p ∉ m.primeFactors := fun h => hp (Finset.mem_inter.mpr ⟨hpS, h⟩)
      simp only [hzero p hp', Nat.cast_zero, mul_zero]
    _ ≤ ∑ p ∈ m.primeFactors, Real.log (p : ℝ) * (m.factorization p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun p _ _ => mul_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg _))
    _ = Real.log (m : ℝ) := by
      rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
      exact Finset.sum_congr rfl (fun p _ => mul_comm _ _)

/-- The prime-factor logarithm sum is exact if the finite set contains the support. -/
theorem prime_log_sum_eq (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (m : ℕ)
    (hm : m.primeFactors ⊆ S) :
    (∑ p ∈ S, Real.log (p : ℝ) * (padicValNat p m : ℝ)) = Real.log (m : ℝ) := by
  classical
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  calc
    (∑ p ∈ S, Real.log (p : ℝ) * (padicValNat p m : ℝ)) =
        ∑ p ∈ S, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Nat.factorization_def m (hS p hp), mul_comm]
    _ = ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      symm
      apply Finset.sum_subset hm
      intro p _ hp
      have hz : m.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hp)
      simp only [hz, Nat.cast_zero, zero_mul]

variable {ι : Type*} [Fintype ι]

/-- The sign-independent part of the local valuation kernel is PSD. -/
theorem primeBaseline_psd (p : ℕ) (a : ι → ℕ) : PSD (primeBaseline p a) := by
  classical
  intro x
  unfold primeBaseline
  rw [KernelBounds.quad_add_smul_kernel]
  simp only [Nat.cast_min]
  apply add_nonneg (min_psd (fun i => padicValNat p (a i)) x)
  apply mul_nonneg
  · split_ifs <;> norm_num
  · exact eq_kernel_psd (fun i => padicValNat p (a i)) x

private theorem arithmetic_psd_mul (K : ι → ι → ℝ) (hK : PSD K)
    (c : ℝ) (hc : 0 ≤ c) : PSD (fun i j => c * K i j) := by
  intro x
  change 0 ≤ KernelBounds.form (fun i j => c * K i j) x x
  rw [KernelBounds.form_smul_kernel]
  exact mul_nonneg hc (hK x)

omit [Fintype ι] in
private theorem arithmetic_ultra_mul (K : ι → ι → ℝ) (hK : Ultra K)
    (c : ℝ) (hc : 0 ≤ c) : Ultra (fun i j => c * K i j) where
  symm i j := congrArg (fun t => c * t) (hK.symm i j)
  nonneg i j := mul_nonneg hc (hK.nonneg i j)
  diag i j := mul_le_mul_of_nonneg_left (hK.diag i j) hc
  triangle i j k := by
    rw [← mul_min_of_nonneg _ _ hc]
    exact mul_le_mul_of_nonneg_left (hK.triangle i j k) hc

omit [Fintype ι] in
private theorem arithmetic_cut_mul (e : ι → ℝ) (K : ι → ι → ℝ)
    (c : ℝ) (i j : ι) :
    cut e (fun i j => c * K i j) i j = c * cut e K i j := by
  classical
  unfold cut
  split_ifs <;> simp

/-- Positive distinct natural numbers whose off-diagonal pairwise sums have all
prime factors in `S` give ultrametric sign kernels with strictly negative signed
off-diagonal sum and a conditionally negative semidefinite sum of cuts. No
assumption on the prime factors of the diagonal sums is needed. -/
theorem exists_sum_kernels (a : ι → ℕ) (hpos : ∀ i, 0 < a i)
    (hinj : Function.Injective a) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hsmooth : ∀ i j, i ≠ j → (a i + a j).primeFactors ⊆ S) :
    ∃ (e : S → ι → ℝ) (Q : S → ι → ι → ℝ),
      (∀ p, Ultra (Q p)) ∧
      (∀ p i, e p i = 1 ∨ e p i = -1) ∧
      (∀ i j, i ≠ j → (∑ p : S, e p i * e p j * Q p i j) < 0) ∧
      CND (fun i j => ∑ p : S, cut (e p) (Q p) i j) := by
  classical
  choose e q he hq hsum hdiff using
    fun p : S => exists_prime_kernel a hpos hinj (p : ℕ) (hS p p.property)
  let Q : S → ι → ι → ℝ := fun p i j => Real.log (p : ℕ) * q p i j
  have hQ (p : S) : Ultra (Q p) :=
    arithmetic_ultra_mul (q p) (hq p) (Real.log (p : ℕ)) (Real.log_natCast_nonneg _)
  have hlog_le (m : ℕ) :
      (∑ p : S, Real.log (p : ℕ) * (padicValNat p m : ℝ)) ≤ Real.log (m : ℝ) := by
    rw [Finset.sum_coe_sort S (fun p : ℕ => Real.log (p : ℝ) * (padicValNat p m : ℝ))]
    exact prime_log_sum_le S hS m
  have hlog_sum (i j : ι) (hij : i ≠ j) :
      (∑ p : S, Real.log (p : ℕ) * (padicValNat p (a i + a j) : ℝ)) =
        Real.log (a i + a j : ℕ) := by
    rw [Finset.sum_coe_sort S
      (fun p : ℕ => Real.log (p : ℝ) * (padicValNat p (a i + a j) : ℝ))]
    exact prime_log_sum_eq S hS (a i + a j) (hsmooth i j hij)
  let M : ι → ι → ℝ := fun i j =>
    ∑ p : S, Real.log (p : ℕ) * primeBaseline p a i j
  let C : ι → ι → ℝ := fun i j => ∑ p : S, cut (e p) (Q p) i j
  have hM : PSD M := by
    apply KernelBounds.sum_psd
    intro p
    exact arithmetic_psd_mul (primeBaseline p a) (primeBaseline_psd p a)
      (Real.log (p : ℕ)) (Real.log_natCast_nonneg _)
  have hval (p : S) (i j : ι) :
      Real.log (p : ℕ) * (padicValNat p (a i + a j) : ℝ) =
        Real.log (p : ℕ) * primeBaseline p a i j + cut (e p) (Q p) i j := by
    dsimp only [Q]
    rw [arithmetic_cut_mul, hsum p i j, mul_add]
  have hdecomp (i j : ι) :
      (∑ p : S, Real.log (p : ℕ) * (padicValNat p (a i + a j) : ℝ)) =
        M i j + C i j := by
    dsimp only [M, C]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p _ => hval p i j)
  refine ⟨e, Q, hQ, he, ?_, ?_⟩
  · intro i j hij
    have hdpos : 0 < ((a i : ℤ) - (a j : ℤ)).natAbs := by
      apply Int.natAbs_sub_pos_iff.mpr
      intro heq
      exact hij (hinj (by exact_mod_cast heq))
    have hdlt : ((a i : ℤ) - (a j : ℤ)).natAbs < a i + a j := by
      have hi := hpos i
      have hj := hpos j
      have h : (((a i : ℤ) - (a j : ℤ)).natAbs : ℤ) < ((a i + a j : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs, Nat.cast_add, abs_lt]
        constructor <;> omega
      exact_mod_cast h
    have hlt : Real.log (((a i : ℤ) - (a j : ℤ)).natAbs : ℝ) <
        Real.log (a i + a j : ℕ) :=
      Real.log_lt_log (by exact_mod_cast hdpos) (by exact_mod_cast hdlt)
    have hB (p : S) : e p i * e p j * Q p i j =
        Real.log (p : ℕ) * ((padicValInt p ((a i : ℤ) - (a j : ℤ)) : ℝ) -
          (padicValNat p (a i + a j) : ℝ)) := by
      dsimp only [Q]
      rw [hdiff p i j hij, hsum p i j]
      rcases he p i with hi | hi <;> rcases he p j with hj | hj <;>
        norm_num [cut, hi, hj]
    calc
      (∑ p : S, e p i * e p j * Q p i j) =
          ∑ p : S, Real.log (p : ℕ) *
            ((padicValInt p ((a i : ℤ) - (a j : ℤ)) : ℝ) -
              (padicValNat p (a i + a j) : ℝ)) :=
        Finset.sum_congr rfl (fun p _ => hB p)
      _ = (∑ p : S, Real.log (p : ℕ) *
              (padicValInt p ((a i : ℤ) - (a j : ℤ)) : ℝ)) -
            ∑ p : S, Real.log (p : ℕ) * (padicValNat p (a i + a j) : ℝ) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
      _ ≤ Real.log (((a i : ℤ) - (a j : ℤ)).natAbs : ℝ) -
            Real.log (a i + a j : ℕ) := by
        rw [hlog_sum i j hij]
        apply sub_le_sub_right
        simpa only [padicValInt] using hlog_le ((a i : ℤ) - (a j : ℤ)).natAbs
      _ < 0 := sub_neg.mpr hlt
  · intro x hx
    change quad C x ≤ 0
    have hL : CND (fun i j => Real.log (a i + a j : ℕ)) := by
      simpa only [Nat.cast_add] using
        log_add_cnd (fun i => (a i : ℝ))
          (fun i => by exact_mod_cast Nat.succ_le_iff.mpr (hpos i))
    have hcompare : quad (fun i j => M i j + C i j) x ≤
        quad (fun i j => Real.log (a i + a j : ℕ)) x := by
      unfold quad
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      change x i * x j * (M i j + C i j) ≤ x i * x j * Real.log (a i + a j : ℕ)
      rw [← hdecomp i j]
      by_cases hij : i = j
      · subst j
        exact mul_le_mul_of_nonneg_left (hlog_le (a i + a i)) (mul_self_nonneg (x i))
      · rw [hlog_sum i j hij]
    have hMC : quad (fun i j => M i j + C i j) x = quad M x + quad C x :=
      KernelBounds.form_add_kernel M C x x
    rw [hMC] at hcompare
    have hnonneg := hM x
    have hnonpos := hL x hx
    linarith

end SumPrime
