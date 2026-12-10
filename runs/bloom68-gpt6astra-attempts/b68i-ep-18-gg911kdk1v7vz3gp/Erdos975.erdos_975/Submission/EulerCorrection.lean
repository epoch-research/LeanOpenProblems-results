import FormalConjecturesUtil

/-!
# Absolutely convergent Euler corrections

For a multiplicative real arithmetic function `b`, summability of the absolute
prime-power tails, both locally and over the primes, implies summability of
`|b n| / n`.  This implication is proved using only the Euler-sum identity for
finitely many primes; it does not assume the global Euler product exists.

After establishing absolute summability, the global Euler product identifies
`∑' n, b n / n` with the product of its local factors.  If all local factors are
positive, summability of their deviations from `1` makes this product nonzero,
and hence positive.
-/

namespace Erdos975

/-- The absolute tail of the local Euler factor, omitting the constant term. -/
noncomputable def eulerAbsTail (b : ArithmeticFunction ℝ) (p : ℕ) : ℝ :=
  ∑' k : ℕ, |b (p ^ (k + 1))| / (p : ℝ) ^ (k + 1)

/-- The local Euler factor of the series `∑' n, b n / n`. -/
noncomputable def eulerFactor (b : ArithmeticFunction ℝ) (p : ℕ) : ℝ :=
  ∑' k : ℕ, b (p ^ k) / (p : ℝ) ^ k

lemma eulerAbsTail_nonneg (b : ArithmeticFunction ℝ) (p : ℕ) :
    0 ≤ eulerAbsTail b p :=
  tsum_nonneg fun _ ↦ div_nonneg (abs_nonneg _) (by positivity)

/-- A nonnegative multiplicative function is summable if its positive-power
prime tails are locally summable and their sums are summable over the primes.
The proof uses only finite-prime Euler sums, not a global Euler product. -/
private lemma summable_of_nonneg_multiplicative_prime_tails (f : ℕ → ℝ)
    (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) (hf : ∀ n, 0 ≤ f n)
    (hmul : ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n)
    (hlocal : ∀ p : Nat.Primes, Summable (fun k : ℕ ↦ f (p ^ (k + 1))))
    (htails : Summable (fun p : Nat.Primes ↦ ∑' k : ℕ, f (p ^ (k + 1)))) :
    Summable f := by
  classical
  let u : ℕ → ℝ := fun p ↦ ∑' k : ℕ, f (p ^ (k + 1))
  have hu (p : ℕ) : 0 ≤ u p := tsum_nonneg fun _ ↦ hf _
  have hlocal' {p : ℕ} (hp : p.Prime) : Summable (fun k : ℕ ↦ ‖f (p ^ k)‖) := by
    simp only [Real.norm_eq_abs, abs_of_nonneg (hf _)]
    exact (summable_nat_add_iff 1).mp (hlocal ⟨p, hp⟩)
  have hfactor {p : ℕ} (hp : p.Prime) : (∑' k : ℕ, f (p ^ k)) = 1 + u p := by
    simpa only [pow_zero, hf₁] using
      (tsum_eq_zero_add' (f := fun k : ℕ ↦ f (p ^ k)) (hlocal ⟨p, hp⟩))
  refine summable_of_sum_le (c := Real.exp (∑' p : Nat.Primes, u p)) hf fun T ↦ ?_
  -- Every nonzero integer in `T` is supported on this finite set of primes.
  let S : Finset ℕ := T.biUnion Nat.primeFactors
  have hT : ∀ n ∈ T.erase 0, n ∈ Nat.factoredNumbers S := by
    intro n hn
    obtain ⟨hn₀, hnT⟩ := Finset.mem_erase.mp hn
    exact Nat.mem_factoredNumbers_of_primeFactors_subset hn₀
      (Finset.subset_biUnion_of_mem Nat.primeFactors hnT)
  have hfinite := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    hf₁ hmul hlocal' S
  calc
    ∑ n ∈ T, f n = ∑ n ∈ T.erase 0, f n := by simp [Finset.sum_erase, hf₀]
    _ = ∑ n ∈ (T.erase 0).subtype (· ∈ Nat.factoredNumbers S), f n :=
      (Finset.sum_subtype_of_mem f hT).symm
    _ ≤ ∏ p ∈ S with p.Prime, ∑' k : ℕ, f (p ^ k) :=
      sum_le_hasSum _ (fun _ _ ↦ hf _) hfinite.2
    _ = ∏ p ∈ S with p.Prime, (1 + u p) := by
      apply Finset.prod_congr rfl
      intro p hp
      exact hfactor (Finset.mem_filter.mp hp).2
    _ ≤ Real.exp (∑ p ∈ S with p.Prime, u p) :=
      Real.prod_one_add_le_exp_sum _ hu
    _ ≤ Real.exp (∑' p : Nat.Primes, u p) := by
      apply Real.exp_le_exp.mpr
      have hsum : (∑ p ∈ S.subtype Nat.Prime, u p) ≤ ∑' p : Nat.Primes, u p :=
        htails.sum_le_tsum (ι := Nat.Primes) (S.subtype Nat.Prime) (fun p _ ↦ hu p)
      simpa only [Finset.sum_subtype_eq_sum_filter] using hsum

/-- **Noncircular absolute summability of an Euler correction.**
Only local prime-power summability and summability of the absolute local tails
over primes are assumed.  In particular, global weighted summability is a
conclusion, not a hypothesis of an Euler-product theorem used in the proof. -/
theorem summable_abs_div_of_local_tails (b : ArithmeticFunction ℝ)
    (hb : b.IsMultiplicative)
    (hlocal : ∀ p : ℕ, p.Prime →
      Summable (fun k : ℕ ↦ |b (p ^ (k + 1))| / (p : ℝ) ^ (k + 1)))
    (htails : Summable (fun p : Nat.Primes ↦ eulerAbsTail b p)) :
    Summable (fun n : ℕ ↦ |b n| / (n : ℝ)) := by
  apply summable_of_nonneg_multiplicative_prime_tails
  · simp
  · simp [hb.1]
  · intro n
    positivity
  · intro m n hmn
    simp only [hb.2 hmn, abs_mul, Nat.cast_mul, mul_div_mul_comm]
  · intro p
    simpa only [Nat.cast_pow] using hlocal p p.property
  · simpa only [eulerAbsTail, Nat.cast_pow] using htails

/-- The deviation of a local factor from `1` is bounded by its absolute tail.
No global convergence hypothesis is needed. -/
lemma abs_eulerFactor_sub_one_le (b : ArithmeticFunction ℝ) (hb : b.IsMultiplicative)
    (p : ℕ)
    (hlocal : Summable (fun k : ℕ ↦ |b (p ^ (k + 1))| / (p : ℝ) ^ (k + 1))) :
    |eulerFactor b p - 1| ≤ eulerAbsTail b p := by
  have hnorm : Summable (fun k : ℕ ↦ ‖b (p ^ (k + 1)) / (p : ℝ) ^ (k + 1)‖) := by
    simpa only [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast] using hlocal
  have hfactor : eulerFactor b p =
      1 + ∑' k : ℕ, b (p ^ (k + 1)) / (p : ℝ) ^ (k + 1) := by
    simpa only [eulerFactor, pow_zero, hb.1, div_one] using
      (tsum_eq_zero_add' (f := fun k : ℕ ↦ b (p ^ k) / (p : ℝ) ^ k) hnorm.of_norm)
  rw [hfactor, add_sub_cancel_left]
  simpa only [eulerAbsTail, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast] using
    norm_tsum_le_tsum_norm hnorm

/-- Absolute summability of the deviations of the local factors from `1`. -/
theorem summable_abs_eulerFactor_sub_one (b : ArithmeticFunction ℝ)
    (hb : b.IsMultiplicative)
    (hlocal : ∀ p : ℕ, p.Prime →
      Summable (fun k : ℕ ↦ |b (p ^ (k + 1))| / (p : ℝ) ^ (k + 1)))
    (htails : Summable (fun p : Nat.Primes ↦ eulerAbsTail b p)) :
    Summable (fun p : Nat.Primes ↦ |eulerFactor b p - 1|) :=
  htails.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun p ↦ abs_eulerFactor_sub_one_le b hb p (hlocal p p.property))

/-- The total absolute deviation is bounded by the total absolute tail. -/
theorem tsum_abs_eulerFactor_sub_one_le (b : ArithmeticFunction ℝ)
    (hb : b.IsMultiplicative)
    (hlocal : ∀ p : ℕ, p.Prime →
      Summable (fun k : ℕ ↦ |b (p ^ (k + 1))| / (p : ℝ) ^ (k + 1)))
    (htails : Summable (fun p : Nat.Primes ↦ eulerAbsTail b p)) :
    (∑' p : Nat.Primes, |eulerFactor b p - 1|) ≤
      ∑' p : Nat.Primes, eulerAbsTail b p :=
  (summable_abs_eulerFactor_sub_one b hb hlocal htails).tsum_le_tsum
    (fun p ↦ abs_eulerFactor_sub_one_le b hb p (hlocal p p.property)) htails

/-- The Euler product of a correction converges to its weighted sum.
The global Euler-product theorem is applied only after absolute summability has
been deduced from the local tails. -/
theorem eulerProduct_hasProd_of_local_tails (b : ArithmeticFunction ℝ)
    (hb : b.IsMultiplicative)
    (hlocal : ∀ p : ℕ, p.Prime →
      Summable (fun k : ℕ ↦ |b (p ^ (k + 1))| / (p : ℝ) ^ (k + 1)))
    (htails : Summable (fun p : Nat.Primes ↦ eulerAbsTail b p)) :
    HasProd (fun p : Nat.Primes ↦ eulerFactor b p)
      (∑' n : ℕ, b n / (n : ℝ)) := by
  let c : ArithmeticFunction ℝ := ⟨fun n ↦ b n / (n : ℝ), by simp⟩
  have hc : c.IsMultiplicative := by
    constructor
    · change b 1 / ((1 : ℕ) : ℝ) = 1
      simp [hb.1]
    · intro m n hmn
      change b (m * n) / ((m * n : ℕ) : ℝ) = (b m / (m : ℝ)) * (b n / (n : ℝ))
      simp only [hb.2 hmn, Nat.cast_mul, mul_div_mul_comm]
  have hglobal : Summable (fun n : ℕ ↦ ‖c n‖) := by
    simpa only [c, ArithmeticFunction.coe_mk, Real.norm_eq_abs, abs_div, Nat.abs_cast] using
      summable_abs_div_of_local_tails b hb hlocal htails
  simpa only [c, ArithmeticFunction.coe_mk, Nat.cast_pow, eulerFactor] using
    hc.eulerProduct_hasProd hglobal

/-- **Positivity of a convergent Euler correction.** Local absolute tails are
summable locally and over the primes, and every signed local factor is positive.
These local hypotheses imply strict positivity of the global weighted sum. -/
theorem tsum_div_pos_of_local_factors_pos (b : ArithmeticFunction ℝ)
    (hb : b.IsMultiplicative)
    (hlocal : ∀ p : ℕ, p.Prime →
      Summable (fun k : ℕ ↦ |b (p ^ (k + 1))| / (p : ℝ) ^ (k + 1)))
    (htails : Summable (fun p : Nat.Primes ↦ eulerAbsTail b p))
    (hpos : ∀ p : ℕ, p.Prime → 0 < eulerFactor b p) :
    0 < ∑' n : ℕ, b n / (n : ℝ) := by
  have hprod := eulerProduct_hasProd_of_local_tails b hb hlocal htails
  have hdev : Summable (fun p : Nat.Primes ↦ ‖eulerFactor b p - 1‖) := by
    simpa only [Real.norm_eq_abs] using
      summable_abs_eulerFactor_sub_one b hb hlocal htails
  have hne : (∏' p : Nat.Primes, eulerFactor b p) ≠ 0 := by
    simpa only [add_sub_cancel] using
      (tprod_one_add_ne_zero_of_summable (f := fun p : Nat.Primes ↦ eulerFactor b p - 1)
        (fun p ↦ by simpa only [add_sub_cancel] using (hpos p p.property).ne') hdev)
  rw [hprod.tprod_eq] at hne
  exact lt_of_le_of_ne (hprod.nonneg (fun p : Nat.Primes ↦ (hpos p p.property).le)) hne.symm

/-- A quadratic-decay bound outside finitely many bad primes makes the absolute
tails summable over all primes.  No bound at a bad prime is needed here; local
summability at every prime is imposed in the global corollaries below. -/
theorem summable_eulerAbsTail_of_le_inv_sq (b : ArithmeticFunction ℝ)
    (bad : Finset ℕ) (C : ℝ)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ bad → eulerAbsTail b p ≤ C / (p : ℝ) ^ 2) :
    Summable (fun p : Nat.Primes ↦ eulerAbsTail b p) := by
  classical
  have hnat : Summable (fun n : ℕ ↦ C / (n : ℝ) ^ 2) := by
    simpa only [mul_one_div] using
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))).mul_left C
  have hprimes : Summable (fun p : Nat.Primes ↦ C / (p : ℝ) ^ 2) :=
    hnat.comp_injective Nat.Primes.coe_nat_injective
  apply hprimes.of_norm_bounded_eventually
  have hbad : {p : Nat.Primes | (p : ℕ) ∈ bad}.Finite :=
    bad.finite_toSet.preimage Subtype.val_injective.injOn
  filter_upwards [hbad.compl_mem_cofinite] with p hp
  simpa only [Real.norm_eq_abs, abs_of_nonneg (eulerAbsTail_nonneg b p)] using
    hgood p p.property hp

/-- Global absolute summability from locally summable tails with quadratic decay
outside a finite set of bad primes. -/
theorem summable_abs_div_of_local_tails_le_inv_sq (b : ArithmeticFunction ℝ)
    (hb : b.IsMultiplicative)
    (hlocal : ∀ p : ℕ, p.Prime →
      Summable (fun k : ℕ ↦ |b (p ^ (k + 1))| / (p : ℝ) ^ (k + 1)))
    (bad : Finset ℕ) (C : ℝ)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ bad → eulerAbsTail b p ≤ C / (p : ℝ) ^ 2) :
    Summable (fun n : ℕ ↦ |b n| / (n : ℝ)) :=
  summable_abs_div_of_local_tails b hb hlocal
    (summable_eulerAbsTail_of_le_inv_sq b bad C hgood)

/-- Positivity from positive local factors and quadratic decay of the absolute
tails outside finitely many bad primes. -/
theorem tsum_div_pos_of_local_factors_pos_of_le_inv_sq (b : ArithmeticFunction ℝ)
    (hb : b.IsMultiplicative)
    (hlocal : ∀ p : ℕ, p.Prime →
      Summable (fun k : ℕ ↦ |b (p ^ (k + 1))| / (p : ℝ) ^ (k + 1)))
    (bad : Finset ℕ) (C : ℝ)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ bad → eulerAbsTail b p ≤ C / (p : ℝ) ^ 2)
    (hpos : ∀ p : ℕ, p.Prime → 0 < eulerFactor b p) :
    0 < ∑' n : ℕ, b n / (n : ℝ) :=
  tsum_div_pos_of_local_factors_pos b hb hlocal
    (summable_eulerAbsTail_of_le_inv_sq b bad C hgood) hpos

end Erdos975
