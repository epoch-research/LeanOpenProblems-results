import Submission.Fibres

/-!
# Finite prime alphabets and Rankin bounds

The general bound counts distinct squarefree integers supported on a finite
prime pool. Unique factorization identifies these integers with their bounded
prime subsets. The powerset expansion gives a finite Euler product, bounded by
the exponential of a finite reciprocal-power sum.

For a positive exact lambda label `M`, `E M` is an explicit eligible alphabet.
Korselt's criterion places every prime factor of an actual Carmichael fibre
member in this alphabet. All estimates here are finite; no density hypothesis,
prime-distribution theorem, or counting asymptotic is asserted.
-/

namespace CarmichaelPrimeAlphabet

open scoped BigOperators

/-- Subsets whose product satisfies the inclusive real height cutoff. -/
noncomputable def boundedSubsets (P : Finset ℕ) (x : ℝ) : Finset (Finset ℕ) := by
  classical
  exact P.powerset.filter (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) ≤ x)

@[simp] theorem mem_boundedSubsets {P S : Finset ℕ} {x : ℝ} :
    S ∈ boundedSubsets P x ↔ S ⊆ P ∧ ((∏ p ∈ S, p : ℕ) : ℝ) ≤ x := by
  classical
  simp [boundedSubsets]

/-- Distinct integers, not certificates. The empty subset contributes `1`
exactly when the cutoff permits it. -/
noncomputable def squarefreeProducts (P : Finset ℕ) (x : ℝ) : Finset ℕ :=
  (boundedSubsets P x).image (fun S => ∏ p ∈ S, p)

/-- For a prime pool this is exactly the set of bounded squarefree integers
whose prime factors lie in the pool. In particular, zero is excluded. -/
@[simp] theorem mem_squarefreeProducts {P : Finset ℕ} {x : ℝ} {n : ℕ}
    (hP : ∀ p ∈ P, p.Prime) :
    n ∈ squarefreeProducts P x ↔
      Squarefree n ∧ n.primeFactors ⊆ P ∧ (n : ℝ) ≤ x := by
  classical
  simp only [squarefreeProducts, Finset.mem_image]
  constructor
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨hsub, hheight⟩ := mem_boundedSubsets.mp hS
    have hprime : ∀ p ∈ S, p.Prime := fun p hp => hP p (hsub hp)
    refine ⟨CarmichaelCertificates.squarefree_prime_prod hprime, ?_, hheight⟩
    simpa only [Nat.primeFactors_prod hprime] using hsub
  · rintro ⟨hsq, hsub, hheight⟩
    refine ⟨n.primeFactors, mem_boundedSubsets.mpr ⟨hsub, ?_⟩,
      Nat.prod_primeFactors_of_squarefree hsq⟩
    simpa only [Nat.prod_primeFactors_of_squarefree hsq] using hheight

/-- Equality of cardinalities uses unique factorization, rather than counting
possibly repeated presentations of the same integer. -/
theorem card_squarefreeProducts {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (x : ℝ) :
    (squarefreeProducts P x).card = (boundedSubsets P x).card := by
  apply Finset.card_image_of_injOn
  intro S hS T hT heq
  exact CarmichaelCounting.prime_pool_prod_injOn hP
    (mem_boundedSubsets.mp hS).1 (mem_boundedSubsets.mp hT).1 heq

/-- Exact finite Euler-product expansion; no infinite product is used. -/
theorem sum_powerset_rpow_neg (P : Finset ℕ) (s : ℝ) :
    (∑ S ∈ P.powerset, ((∏ p ∈ S, p : ℕ) : ℝ) ^ (-s)) =
      ∏ p ∈ P, (1 + (p : ℝ) ^ (-s)) := by
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro S _
  rw [Nat.cast_prod]
  exact (Real.finsetProd_rpow S (fun p : ℕ => (p : ℝ))
    (fun p _ => Nat.cast_nonneg p) (-s)).symm

/-- Rankin's bound for bounded subsets of a finite prime pool. -/
theorem card_boundedSubsets_le_rankin {P : Finset ℕ} {x s : ℝ}
    (hP : ∀ p ∈ P, p.Prime) (hx : 1 ≤ x) (hs : 0 < s) :
    ((boundedSubsets P x).card : ℝ) ≤
      x ^ s * ∏ p ∈ P, (1 + (p : ℝ) ^ (-s)) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  calc
    ((boundedSubsets P x).card : ℝ) =
        ∑ _S ∈ boundedSubsets P x, (1 : ℝ) := by simp
    _ ≤ ∑ S ∈ boundedSubsets P x,
        x ^ s * ((∏ p ∈ S, p : ℕ) : ℝ) ^ (-s) := by
      apply Finset.sum_le_sum
      intro S hS
      obtain ⟨hsub, hheight⟩ := mem_boundedSubsets.mp hS
      have hn : 0 < ((∏ p ∈ S, p : ℕ) : ℝ) := by
        exact_mod_cast (Finset.prod_pos (fun p hp => (hP p (hsub hp)).pos))
      calc
        (1 : ℝ) = ((∏ p ∈ S, p : ℕ) : ℝ) ^ s *
            ((∏ p ∈ S, p : ℕ) : ℝ) ^ (-s) := by
          rw [← Real.rpow_add hn, add_neg_cancel, Real.rpow_zero]
        _ ≤ x ^ s * ((∏ p ∈ S, p : ℕ) : ℝ) ^ (-s) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hn.le hheight hs.le)
            (Real.rpow_nonneg hn.le _)
    _ = x ^ s * ∑ S ∈ boundedSubsets P x,
        ((∏ p ∈ S, p : ℕ) : ℝ) ^ (-s) := (Finset.mul_sum _ _ _).symm
    _ ≤ x ^ s * ∑ S ∈ P.powerset,
        ((∏ p ∈ S, p : ℕ) : ℝ) ^ (-s) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hx0 _)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro S hS
        exact Finset.mem_powerset.mpr (mem_boundedSubsets.mp hS).1
      · intro S _ _
        exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    _ = x ^ s * ∏ p ∈ P, (1 + (p : ℝ) ^ (-s)) := by
      rw [sum_powerset_rpow_neg]

/-- Rankin's bound for the cardinality of the actual squarefree products. -/
theorem card_squarefreeProducts_le_rankin {P : Finset ℕ} {x s : ℝ}
    (hP : ∀ p ∈ P, p.Prime) (hx : 1 ≤ x) (hs : 0 < s) :
    ((squarefreeProducts P x).card : ℝ) ≤
      x ^ s * ∏ p ∈ P, (1 + (p : ℝ) ^ (-s)) := by
  rw [card_squarefreeProducts hP]
  exact card_boundedSubsets_le_rankin hP hx hs

/-- Any set of bounded squarefree integers supported on the pool obeys the
same bound. Its finiteness follows from the displayed finite superset. -/
theorem ncard_le_rankin_of_squarefree {P : Finset ℕ} {A : Set ℕ} {x s : ℝ}
    (hP : ∀ p ∈ P, p.Prime) (hx : 1 ≤ x) (hs : 0 < s)
    (hA : ∀ n ∈ A, Squarefree n ∧ n.primeFactors ⊆ P ∧ (n : ℝ) ≤ x) :
    (A.ncard : ℝ) ≤ x ^ s * ∏ p ∈ P, (1 + (p : ℝ) ^ (-s)) := by
  have hsub : A ⊆ (↑(squarefreeProducts P x) : Set ℕ) :=
    fun n hn => (mem_squarefreeProducts hP).mpr (hA n hn)
  have hcard : A.ncard ≤ (squarefreeProducts P x).card := by
    simpa only [Set.ncard_coe_finset] using
      Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  exact (Nat.cast_le.mpr hcard).trans (card_squarefreeProducts_le_rankin hP hx hs)

/-- The finite Euler product is bounded by the exponential of its finite
reciprocal-power sum. This step does not even require primality. -/
theorem rankin_product_le_exp (P : Finset ℕ) {x s : ℝ} (hx : 0 ≤ x) :
    x ^ s * (∏ p ∈ P, (1 + (p : ℝ) ^ (-s))) ≤
      x ^ s * Real.exp (∑ p ∈ P, (p : ℝ) ^ (-s)) :=
  mul_le_mul_of_nonneg_left
    (Real.prod_one_add_le_exp_sum P (fun p => Real.rpow_nonneg (Nat.cast_nonneg p) _))
    (Real.rpow_nonneg hx _)

/-- The two successive finite prime-pool bounds, for distinct integers. -/
theorem prime_pool_rankin {P : Finset ℕ} {x s : ℝ}
    (hP : ∀ p ∈ P, p.Prime) (hx : 1 ≤ x) (hs : 0 < s) :
    ((squarefreeProducts P x).card : ℝ) ≤
        x ^ s * (∏ p ∈ P, (1 + (p : ℝ) ^ (-s))) ∧
      x ^ s * (∏ p ∈ P, (1 + (p : ℝ) ^ (-s))) ≤
        x ^ s * Real.exp (∑ p ∈ P, (p : ℝ) ^ (-s)) :=
  ⟨card_squarefreeProducts_le_rankin hP hx hs,
    rankin_product_le_exp P (zero_le_one.trans hx)⟩

/-- An explicit, computable eligible alphabet. For positive `M` the height
restriction is automatic from primality and `p - 1 ∣ M`. -/
def E (M : ℕ) : Finset ℕ :=
  (Finset.range (M + 2)).filter (fun p => p.Prime ∧ p - 1 ∣ M ∧ p.Coprime M)

@[simp] theorem mem_E {M p : ℕ} :
    p ∈ E M ↔ p < M + 2 ∧ p.Prime ∧ p - 1 ∣ M ∧ p.Coprime M := by
  simp [E]

/-- The alphabet has no extra height restriction when the label is positive. -/
theorem mem_E_iff {M p : ℕ} (hM : 0 < M) :
    p ∈ E M ↔ p.Prime ∧ p - 1 ∣ M ∧ p.Coprime M := by
  constructor
  · exact fun hp => (mem_E.mp hp).2
  · intro hp
    have hle := Nat.le_of_dvd hM hp.2.1
    have hp2 := hp.1.two_le
    exact mem_E.mpr ⟨by omega, hp⟩

theorem prime_of_mem_E {M p : ℕ} (hp : p ∈ E M) : p.Prime :=
  (mem_E.mp hp).2.1

/-- Explicit height of each eligible prime. -/
theorem le_of_mem_E {M p : ℕ} (hp : p ∈ E M) : p ≤ M + 1 := by
  have := (mem_E.mp hp).1
  omega

theorem E_subset_Icc (M : ℕ) : E M ⊆ Finset.Icc 2 (M + 1) := by
  intro p hp
  exact Finset.mem_Icc.mpr ⟨(prime_of_mem_E hp).two_le, le_of_mem_E hp⟩

/-- A finite height/cardinality bound, without a prime-density estimate. -/
theorem card_E_le (M : ℕ) : (E M).card ≤ M := by
  calc
    (E M).card ≤ (Finset.Icc 2 (M + 1)).card := Finset.card_le_card (E_subset_Icc M)
    _ = M := by simp [Nat.card_Icc]

/-- Korselt supplies squarefreeness and lambda divisibility. A prime divisor
also cannot divide `M`, since `M` divides `n - 1`. -/
theorem prime_mem_E_of_dvd {n M p : ℕ} (hM : 0 < M)
    (hn : IsCarmichael n) (hLam : ArithmeticFunction.carmichael n = M)
    (hp : p.Prime) (hpn : p ∣ n) : p ∈ E M := by
  obtain ⟨hn1, _, hsq, hshift⟩ := (CarmichaelCertificates.iff_korselt n).mp hn
  have hLamn : ArithmeticFunction.carmichael n ∣ n - 1 :=
    (CarmichaelCertificates.carmichael_dvd_iff_prime_sub_one_dvd hsq).mpr hshift
  have hpred : p - 1 ∣ M :=
    (CarmichaelCertificates.carmichael_dvd_iff_prime_sub_one_dvd hsq).mp
      (by rw [hLam]) p hp hpn
  have hnM : n.Coprime M := by
    apply Nat.Coprime.coprime_dvd_right (hLam ▸ hLamn)
    exact (Nat.coprime_self_sub_right hn1.le).mpr (Nat.coprime_one_right n)
  exact (mem_E_iff hM).mpr ⟨hp, hpred, Nat.Coprime.coprime_dvd_left hpn hnM⟩

/-- The canonical full prime-factor set lies in the eligible alphabet. -/
theorem primeFactors_subset_E {n M : ℕ} (hM : 0 < M)
    (hn : IsCarmichael n) (hLam : ArithmeticFunction.carmichael n = M) :
    n.primeFactors ⊆ E M := by
  intro p hp
  have hp' := Nat.mem_primeFactors.mp hp
  exact prime_mem_E_of_dvd hM hn hLam hp'.1 hp'.2.1

/-- An entirely finite envelope for the reciprocal-power sum, valid for any
real exponent. It is a sum over integers, not an analytic density assertion. -/
theorem sum_E_rpow_neg_le_Icc (M : ℕ) (s : ℝ) :
    (∑ p ∈ E M, (p : ℝ) ^ (-s)) ≤
      ∑ k ∈ Finset.Icc 2 (M + 1), (k : ℝ) ^ (-s) := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (E_subset_Icc M)
    (fun k _ _ => Real.rpow_nonneg (Nat.cast_nonneg k) _)

/-- The ordinary reciprocal sum is bounded by a finite integer sum. -/
theorem sum_E_reciprocal_le_Icc (M : ℕ) :
    (∑ p ∈ E M, (1 : ℝ) / p) ≤
      ∑ k ∈ Finset.Icc 2 (M + 1), (1 : ℝ) / k := by
  simpa only [Real.rpow_neg_one, one_div] using sum_E_rpow_neg_le_Icc M 1

/-- A crude but unconditional finite bound by the size of the alphabet. -/
theorem sum_E_rpow_neg_le_card (M : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (∑ p ∈ E M, (p : ℝ) ^ (-s)) ≤ (E M).card * (2 : ℝ) ^ (-s) := by
  calc
    (∑ p ∈ E M, (p : ℝ) ^ (-s)) ≤ ∑ _p ∈ E M, (2 : ℝ) ^ (-s) := by
      apply Finset.sum_le_sum
      intro p hp
      exact Real.rpow_le_rpow_of_nonpos (by norm_num)
        (by exact_mod_cast (prime_of_mem_E hp).two_le) (neg_nonpos.mpr hs)
    _ = (E M).card * (2 : ℝ) ^ (-s) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Combining only the finite height and reciprocal-power bounds. -/
theorem sum_E_rpow_neg_le (M : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (∑ p ∈ E M, (p : ℝ) ^ (-s)) ≤ (M : ℝ) * (2 : ℝ) ^ (-s) :=
  (sum_E_rpow_neg_le_card M hs).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_E_le M))
      (Real.rpow_nonneg (by norm_num) _))

/-- Every member of the actual fibre is one of the bounded squarefree
products. This is an inclusion, not an identification with all certificates. -/
theorem fibre_subset_squarefreeProducts (x : ℝ) {M : ℕ} (hM : 0 < M) :
    CarmichaelFibres.fibre x M ⊆ (↑(squarefreeProducts (E M) x) : Set ℕ) := by
  intro n hn
  apply (mem_squarefreeProducts (fun _ hp => prime_of_mem_E hp)).mpr
  exact ⟨((CarmichaelCertificates.iff_korselt n).mp hn.1).2.2.1,
    primeFactors_subset_E hM hn.1 hn.2.2, hn.2.1⟩

/-- The real cardinality is exactly the existing `F`, counting actual
Carmichael integers once each, with the inclusive cutoff unchanged. -/
theorem F_le_card_squarefreeProducts (x : ℝ) {M : ℕ} (hM : 0 < M) :
    CarmichaelFibres.F x M ≤ ((squarefreeProducts (E M) x).card : ℝ) := by
  apply Nat.cast_le.mpr
  simpa only [Set.ncard_coe_finset] using
    Set.ncard_le_ncard (fibre_subset_squarefreeProducts x hM) (Finset.finite_toSet _)

/-- The finite prime-alphabet Rankin bound for the actual exact-lambda fibre. -/
theorem F_le_rankin_product {x s : ℝ} {M : ℕ}
    (hx : 1 ≤ x) (hs : 0 < s) (hM : 0 < M) :
    CarmichaelFibres.F x M ≤
      x ^ s * ∏ p ∈ E M, (1 + (p : ℝ) ^ (-s)) :=
  (F_le_card_squarefreeProducts x hM).trans
    (card_squarefreeProducts_le_rankin (fun _ hp => prime_of_mem_E hp) hx hs)

/-- Both requested inequalities, without an assumption on prime density or
on the size of the actual fibre. -/
theorem F_rankin {x s : ℝ} {M : ℕ}
    (hx : 1 ≤ x) (hs : 0 < s) (hM : 0 < M) :
    CarmichaelFibres.F x M ≤
        x ^ s * (∏ p ∈ E M, (1 + (p : ℝ) ^ (-s))) ∧
      x ^ s * (∏ p ∈ E M, (1 + (p : ℝ) ^ (-s))) ≤
        x ^ s * Real.exp (∑ p ∈ E M, (p : ℝ) ^ (-s)) :=
  ⟨F_le_rankin_product hx hs hM, rankin_product_le_exp (E M) (zero_le_one.trans hx)⟩

/-- Exponential form of the actual fibre bound, with a finite exponent sum. -/
theorem F_le_rankin_exp {x s : ℝ} {M : ℕ}
    (hx : 1 ≤ x) (hs : 0 < s) (hM : 0 < M) :
    CarmichaelFibres.F x M ≤
      x ^ s * Real.exp (∑ p ∈ E M, (p : ℝ) ^ (-s)) :=
  (F_rankin hx hs hM).1.trans (F_rankin hx hs hM).2

end CarmichaelPrimeAlphabet
