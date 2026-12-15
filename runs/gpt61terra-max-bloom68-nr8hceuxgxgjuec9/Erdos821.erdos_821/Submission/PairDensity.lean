import Submission.SelbergDenominator

/-!
# Local densities for two prime linear forms

The completely multiplicative density is `ν(p)=1/p` when `p` divides `k`
and `ν(p)=2/p` otherwise.  We also compare it to the count of divisors
coprime to `k`, providing the arithmetic input for the denominator bound.
-/

noncomputable section
open scoped BigOperators ArithmeticFunction.Omega ArithmeticFunction.omega ArithmeticFunction.zeta
open Finset Nat ArithmeticFunction
open Erdos821.SieveDenominator
namespace Erdos821.PairDensity

/-- The prime factors, counted with multiplicity, that do not divide the cofactor. -/
def outsideCount (k n : ℕ) : ℕ :=
  ((UniqueFactorizationMonoid.normalizedFactors n).filter (fun p => ¬p ∣ k)).card

@[simp] theorem outsideCount_one (k : ℕ) : outsideCount k 1 = 0 := by
  simp [outsideCount]

theorem outsideCount_mul (k m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    outsideCount k (m * n) = outsideCount k m + outsideCount k n := by
  simp [outsideCount, UniqueFactorizationMonoid.normalizedFactors_mul hm hn,
    Multiset.filter_add, Multiset.card_add]

@[simp] theorem outsideCount_prime (k p : ℕ) (hp : p.Prime) :
    outsideCount k p = if p ∣ k then 0 else 1 := by
  simp only [outsideCount, Nat.factors_eq, Nat.primeFactorsList_prime hp]
  rw [Multiset.coe_singleton, Multiset.filter_singleton]
  by_cases h : p ∣ k <;> simp [h]

theorem outsideCount_le_cardFactors (k n : ℕ) : outsideCount k n ≤ Ω n := by
  rw [outsideCount, ArithmeticFunction.cardFactors_apply, ← Multiset.coe_card, ← Nat.factors_eq]
  exact Multiset.card_le_card (Multiset.filter_le _ _)

/-- Completely multiplicative density with local value `1/p` or `2/p`. -/
def pairNu (k : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else (2 : ℝ) ^ outsideCount k n / n, by simp⟩

@[simp] theorem pairNu_zero (k : ℕ) : pairNu k 0 = 0 := by simp

theorem pairNu_apply (k n : ℕ) (hn : n ≠ 0) :
    pairNu k n = (2 : ℝ) ^ outsideCount k n / n := by simp [pairNu, hn]

theorem pairNu_complete (k : ℕ) : CompletelyMultiplicative (pairNu k) := by
  constructor
  · simp [pairNu]
  intro m n
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  rw [pairNu_apply _ _ (mul_ne_zero hm hn), pairNu_apply _ _ hm, pairNu_apply _ _ hn,
      outsideCount_mul _ _ _ hm hn, pow_add, Nat.cast_mul, mul_div_mul_comm]

theorem pairNu_nonneg (k n : ℕ) : 0 ≤ pairNu k n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [pairNu_apply _ _ hn]
  positivity

theorem pairNu_prime (k p : ℕ) (hp : p.Prime) :
    pairNu k p = (if p ∣ k then 1 else 2) / (p : ℝ) := by
  rw [pairNu_apply _ _ hp.ne_zero, outsideCount_prime k p hp]
  split_ifs <;> simp

theorem pairNu_pos_prime (k p : ℕ) (hp : p.Prime) : 0 < pairNu k p := by
  rw [pairNu_prime _ _ hp]
  have : (0 : ℝ) < p := by exact_mod_cast hp.pos
  split_ifs <;> positivity

theorem pairNu_lt_one_prime (k p : ℕ) (hp : p.Prime) (hk : Even k) : pairNu k p < 1 := by
  rw [pairNu_prime _ _ hp]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpp : (0 : ℝ) < p := by positivity
  split_ifs with h
  · exact (div_lt_one hpp).2 (by linarith)
  · apply (div_lt_one hpp).2
    have : p ≠ 2 := by
      intro h2
      apply h
      rcases hk with ⟨t, rfl⟩
      subst p
      simp [← two_mul]
    have : 3 ≤ p := by have := hp.two_le; omega
    exact_mod_cast this

-- If `n` is squarefree, its density numerator is bounded by the number of
-- choices of local roots, hence by `2^ω(n)`.
theorem pairNu_mul_le_two_pow_omega (k n : ℕ) (hn : Squarefree n) :
    pairNu k n * n ≤ (2 : ℝ) ^ ω n := by
  rw [pairNu_apply _ _ hn.ne_zero]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne_zero
  rw [div_mul_cancel₀ _ hnR]
  apply pow_le_pow_right₀ (by norm_num)
  rw [(ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hn.ne_zero).2 hn]
  exact outsideCount_le_cardFactors k n

/-- Multiplicative indicator of integers coprime to `k`, with value zero at zero. -/
def coprimeIndicator (k : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≠ 0 ∧ n.Coprime k then 1 else 0, by simp⟩

theorem coprimeIndicator_complete (k : ℕ) :
    CompletelyMultiplicative (coprimeIndicator k) := by
  constructor
  · simp [coprimeIndicator]
  intro m n
  by_cases hm : m = 0
  · simp [coprimeIndicator, hm]
  by_cases hn : n = 0
  · simp [coprimeIndicator, hn]
  simp only [coprimeIndicator, coe_mk, Nat.coprime_mul_iff_left]
  by_cases hcm : m.Coprime k <;> by_cases hcn : n.Coprime k <;>
    try simp only [hcm, hcn, false_and, and_false, ↓reduceIte, zero_mul, mul_zero]
  rw [if_pos ⟨mul_ne_zero hm hn, hcm, hcn⟩, if_pos ⟨hm, hcm⟩, if_pos ⟨hn, hcn⟩]
  norm_num

/-- The number of divisors coprime to `k`, as a real arithmetic function. -/
def goodDivisorCount (k : ℕ) : ArithmeticFunction ℝ :=
  coprimeIndicator k * (ζ : ArithmeticFunction ℝ)

theorem goodDivisorCount_mult (k : ℕ) : (goodDivisorCount k).IsMultiplicative :=
  (coprimeIndicator_complete k).isMultiplicative.mul CompletelyMultiplicative.zeta.isMultiplicative

theorem goodDivisorCount_apply (k n : ℕ) :
    goodDivisorCount k n = ∑ d ∈ n.divisors, if d.Coprime k then 1 else 0 := by
  rw [goodDivisorCount, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => coprimeIndicator k a * (ζ : ArithmeticFunction ℝ) b)]
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 : d ≠ 0 := ne_of_gt (Nat.pos_of_mem_divisors hd)
  have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hd).2
  have hdiv0 : n / d ≠ 0 := by
    exact Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0)
      (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_ne_zero hd0))
  simp [coprimeIndicator, hd0, ArithmeticFunction.zeta_apply, hdiv0]

theorem goodDivisorCount_nonneg (k n : ℕ) : 0 ≤ goodDivisorCount k n := by
  rw [goodDivisorCount_apply]
  exact Finset.sum_nonneg fun d hd => by split_ifs <;> norm_num

theorem goodDivisorCount_prime_pow (k p e : ℕ) (hp : p.Prime) :
    goodDivisorCount k (p ^ e) = if p ∣ k then 1 else e + 1 := by
  rw [goodDivisorCount_apply, Nat.divisors_prime_pow hp e, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  by_cases hpk : p ∣ k
  · rw [if_pos hpk]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i hi hi0
      have hiPos : 0 < i := Nat.pos_of_ne_zero hi0
      have hnc : ¬(p ^ i).Coprime k := by
        rw [Nat.coprime_pow_left_iff hiPos, hp.coprime_iff_not_dvd]
        exact not_not.mpr hpk
      simp [hnc]
    · simp
  · rw [if_neg hpk]
    have hcp : p.Coprime k := hp.coprime_iff_not_dvd.mpr hpk
    have hcp' : ∀ i : ℕ, (p ^ i).Coprime k := fun i => hcp.pow_left i
    simp_rw [if_pos (hcp' _)]
    simp

/-- Numerator of the completely multiplicative local density. -/
def outsideWeight (k : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else (2 : ℝ) ^ outsideCount k n, by simp⟩

theorem outsideWeight_complete (k : ℕ) : CompletelyMultiplicative (outsideWeight k) := by
  constructor
  · simp [outsideWeight]
  intro m n
  by_cases hm : m = 0
  · simp [outsideWeight, hm]
  by_cases hn : n = 0
  · simp [outsideWeight, hn]
  simp only [outsideWeight, coe_mk, hm, hn, mul_ne_zero hm hn, ↓reduceIte]
  rw [outsideCount_mul _ _ _ hm hn, pow_add]

theorem outsideWeight_nonneg (k n : ℕ) : 0 ≤ outsideWeight k n := by
  simp only [outsideWeight, coe_mk]
  split_ifs <;> positivity

theorem outsideWeight_prime_pow (k p e : ℕ) (hp : p.Prime) :
    outsideWeight k (p ^ e) = if p ∣ k then 1 else (2 : ℝ)^e := by
  rw [(outsideWeight_complete k).apply_pow, outsideWeight]
  simp only [coe_mk, hp.ne_zero, ↓reduceIte, outsideCount_prime k p hp]
  split_ifs <;> simp

theorem goodDivisorCount_prime_pow_le (k p e : ℕ) (hp : p.Prime) :
    goodDivisorCount k (p ^ e) ≤ outsideWeight k (p ^ e) := by
  rw [goodDivisorCount_prime_pow _ _ _ hp, outsideWeight_prime_pow _ _ _ hp]
  split_ifs with h
  · norm_num
  · have h := Real.mul_add_one_le_add_one_pow (a := 1) (by norm_num) e
    norm_num at h ⊢
    exact h

theorem goodDivisorCount_le_outsideWeight (k n : ℕ) :
    goodDivisorCount k n ≤ outsideWeight k n := by
  by_cases hn : n = 0
  · simp [hn, goodDivisorCount, outsideWeight]
  rw [(goodDivisorCount_mult k).multiplicative_factorization _ hn,
      ((outsideWeight_complete k).isMultiplicative).multiplicative_factorization _ hn]
  apply Finset.prod_le_prod
  · intro p hp
    exact goodDivisorCount_nonneg _ _
  · intro p hp
    exact goodDivisorCount_prime_pow_le _ _ _
      (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp))

theorem pairNu_eq_outsideWeight_div (k n : ℕ) :
    pairNu k n = outsideWeight k n / n := by
  by_cases hn : n = 0 <;> simp [pairNu, outsideWeight, hn]

theorem goodDivisorCount_div_le_pairNu (k n : ℕ) :
    goodDivisorCount k n / n ≤ pairNu k n := by
  rw [pairNu_eq_outsideWeight_div]
  gcongr
  exact goodDivisorCount_le_outsideWeight k n

#print axioms pairNu_complete
#print axioms goodDivisorCount_div_le_pairNu
end Erdos821.PairDensity
