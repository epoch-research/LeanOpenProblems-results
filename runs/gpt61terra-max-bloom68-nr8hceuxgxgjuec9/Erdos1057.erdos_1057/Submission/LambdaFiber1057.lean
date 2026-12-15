import Mathlib

/-!
# Finite Rankin bounds for small Carmichael-function fibers

All arguments in this file use only Mathlib and are independent of the two
conjectural assertions in `Submission.Spec`.  These are finite upper bounds,
not a resolution of Erdős Problem 1057.
-/

open Nat Real Finset Set
open scoped BigOperators

namespace Erdos1057LambdaFiber

/-- The finite pool of primes allowed by a predecessor divisor of `L`. -/
noncomputable def shiftedPrimePool (L : ℕ) : Finset ℕ := by
  classical
  exact (Nat.primesLE (L + 1)).filter (fun p ↦ p - 1 ∣ L)

/-- Squarefree integers up to `X` with all prime predecessors dividing `L`. -/
def predecessorFiber (L : ℕ) (X : ℝ) : Set ℕ :=
  {n | Squarefree n ∧ (n : ℝ) ≤ X ∧ ∀ p : ℕ, p.Prime → p ∣ n → p - 1 ∣ L}

/-- Squarefree integers up to `X` whose Carmichael exponent divides `L`. -/
def lambdaFiber (L : ℕ) (X : ℝ) : Set ℕ :=
  {n | Squarefree n ∧ (n : ℝ) ≤ X ∧ ArithmeticFunction.carmichael n ∣ L}

/-- The fiber is genuinely finite, so its `Set.ncard` is an ordinary finite count. -/
theorem predecessorFiber_finite (L : ℕ) (X : ℝ) : (predecessorFiber L X).Finite := by
  apply (Finset.finite_toSet (Finset.range (⌊X⌋₊ + 1))).subset
  intro n hn
  apply Finset.mem_coe.mpr
  apply Finset.mem_range.mpr
  exact Nat.lt_succ_of_le (Nat.le_floor hn.2.1)

/-- Subsets of the pool whose product is at most `X`. -/
noncomputable def boundedPoolSubsets (L : ℕ) (X : ℝ) : Finset (Finset ℕ) := by
  classical
  exact (shiftedPrimePool L).powerset.filter
    (fun t ↦ (∏ p ∈ t, (p : ℝ)) ≤ X)

theorem mem_shiftedPrimePool {L p : ℕ} :
    p ∈ shiftedPrimePool L ↔ p ≤ L + 1 ∧ p.Prime ∧ p - 1 ∣ L := by
  classical
  simp [shiftedPrimePool, Nat.mem_primesLE, and_assoc]

/-- Rankin's inequality for a finite family of prime subset-products. -/
theorem boundedPoolSubsets_card_le (L : ℕ) (X s : ℝ) (hX : 0 ≤ X) (hs : 0 ≤ s) :
    ((boundedPoolSubsets L X).card : ℝ) ≤
      X ^ s * ∏ p ∈ shiftedPrimePool L, (1 + (p : ℝ) ^ (-s)) := by
  classical
  let F := boundedPoolSubsets L X
  have hpoint : ∀ t ∈ F, (1 : ℝ) ≤ X ^ s * ∏ p ∈ t, (p : ℝ) ^ (-s) := by
    intro t ht
    have ht' : t ⊆ shiftedPrimePool L ∧ (∏ p ∈ t, (p : ℝ)) ≤ X := by
      simpa [F, boundedPoolSubsets] using ht
    have hp : ∀ p ∈ t, 0 < (p : ℝ) := by
      intro p hp
      exact_mod_cast (mem_shiftedPrimePool.mp (ht'.1 hp)).2.1.pos
    have hprod : 0 < ∏ p ∈ t, (p : ℝ) := Finset.prod_pos hp
    have hpow : (∏ p ∈ t, (p : ℝ)) ^ s ≤ X ^ s :=
      Real.rpow_le_rpow hprod.le ht'.2 hs
    have hdiv : (1 : ℝ) ≤ X ^ s / (∏ p ∈ t, (p : ℝ)) ^ s :=
      (one_le_div (Real.rpow_pos_of_pos hprod s)).mpr hpow
    simpa only [Real.finsetProd_rpow t (fun p ↦ (p : ℝ))
      (fun p hpt ↦ (hp p hpt).le) (-s), Real.rpow_neg hprod.le,
      div_eq_mul_inv] using hdiv
  calc
    ((boundedPoolSubsets L X).card : ℝ) = ∑ t ∈ F, (1 : ℝ) := by simp [F]
    _ ≤ ∑ t ∈ F, X ^ s * ∏ p ∈ t, (p : ℝ) ^ (-s) :=
      Finset.sum_le_sum hpoint
    _ = X ^ s * ∑ t ∈ F, ∏ p ∈ t, (p : ℝ) ^ (-s) := by rw [Finset.mul_sum]
    _ ≤ X ^ s * ∑ t ∈ (shiftedPrimePool L).powerset,
        ∏ p ∈ t, (p : ℝ) ^ (-s) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hX _)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro t ht hnot
        exact Finset.prod_nonneg fun p hp ↦ Real.rpow_nonneg (Nat.cast_nonneg p) _
    _ = X ^ s * ∏ p ∈ shiftedPrimePool L, (1 + (p : ℝ) ^ (-s)) := by
      rw [Finset.prod_one_add]

/-- Unique factorization covers the entire fiber by bounded pool subsets. -/
theorem predecessorFiber_card_le_prime_product (L : ℕ) (X s : ℝ)
    (hL : 1 ≤ L) (hX : 0 ≤ X) (hs : 0 ≤ s) :
    ((predecessorFiber L X).ncard : ℝ) ≤
      X ^ s * ∏ p ∈ shiftedPrimePool L, (1 + (p : ℝ) ^ (-s)) := by
  classical
  let F := boundedPoolSubsets L X
  let T : Set ℕ := ((F.image fun t ↦ ∏ p ∈ t, p : Finset ℕ) : Set ℕ)
  have hsub : predecessorFiber L X ⊆ T := by
    intro n hn
    have hsq : Squarefree n := hn.1
    have hp : n.primeFactors ⊆ shiftedPrimePool L := by
      intro p hp
      obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
      have hpred : p - 1 ∣ L := hn.2.2 p hprime hdiv
      have hpredle : p - 1 ≤ L := Nat.le_of_dvd (by omega) hpred
      exact mem_shiftedPrimePool.mpr ⟨by omega, hprime, hpred⟩
    have hprod : (∏ p ∈ n.primeFactors, p) = n :=
      Nat.prod_primeFactors_of_squarefree hsq
    have hprodR : (∏ p ∈ n.primeFactors, (p : ℝ)) = (n : ℝ) := by
      rw [← Nat.cast_prod, hprod]
    have hF : n.primeFactors ∈ F := by
      change n.primeFactors ∈ boundedPoolSubsets L X
      simp only [boundedPoolSubsets, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hp, hprodR ▸ hn.2.1⟩
    change n ∈ F.image _
    exact Finset.mem_image.mpr ⟨n.primeFactors, hF, hprod⟩
  have hcard : (predecessorFiber L X).ncard ≤ F.card := by
    calc
      (predecessorFiber L X).ncard ≤ T.ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (F.image fun t ↦ ∏ p ∈ t, p).card := Set.ncard_coe_finset _
      _ ≤ F.card := Finset.card_image_le
  have hcardR : ((predecessorFiber L X).ncard : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hcard
  exact hcardR.trans (boundedPoolSubsets_card_le L X s hX hs)

/-- The predecessor map is injective on the prime pool and lands in `L.divisors`. -/
theorem predecessor_image_subset_divisors (L : ℕ) (hL : 1 ≤ L) :
    (shiftedPrimePool L).image (fun p ↦ p - 1) ⊆ L.divisors := by
  classical
  intro d hd
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
  exact Nat.mem_divisors.mpr ⟨(mem_shiftedPrimePool.mp hp).2.2, by omega⟩

theorem predecessor_injOn (L : ℕ) :
    Set.InjOn (fun p : ℕ ↦ p - 1) (shiftedPrimePool L : Set ℕ) := by
  intro p hp q hq heq
  have hp2 := (mem_shiftedPrimePool.mp hp).2.1.two_le
  have hq2 := (mem_shiftedPrimePool.mp hq).2.1.two_le
  change p - 1 = q - 1 at heq
  omega

/-- The prime weights are dominated by the distinct predecessor-divisor weights. -/
theorem shiftedPrime_sum_le_divisor_sum (L : ℕ) (s : ℝ) (hL : 1 ≤ L) (hs : 0 ≤ s) :
    (∑ p ∈ shiftedPrimePool L, (p : ℝ) ^ (-s)) ≤
      ∑ d ∈ L.divisors, (d : ℝ) ^ (-s) := by
  classical
  calc
    (∑ p ∈ shiftedPrimePool L, (p : ℝ) ^ (-s)) ≤
        ∑ p ∈ shiftedPrimePool L, ((p - 1 : ℕ) : ℝ) ^ (-s) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp2 := (mem_shiftedPrimePool.mp hp).2.1.two_le
      have hpos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p - 1 by omega)
      have hle : (((p - 1 : ℕ) : ℝ)) ≤ (p : ℝ) := by exact_mod_cast (Nat.sub_le p 1)
      exact Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)
    _ = ∑ d ∈ (shiftedPrimePool L).image (fun p : ℕ ↦ (p - 1 : ℕ)), (d : ℝ) ^ (-s) := by
      symm
      exact Finset.sum_image (predecessor_injOn L)
    _ ≤ ∑ d ∈ L.divisors, (d : ℝ) ^ (-s) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (predecessor_image_subset_divisors L hL)
      intro d hd hnot
      exact Real.rpow_nonneg (Nat.cast_nonneg d) _

/-- The unconditional finite Rankin bound.  It actually holds for all `s ≥ 0`
and `X ≥ 0`; the requested range `X ≥ 1`, `0 ≤ s ≤ 1` is included. -/
theorem predecessorFiber_rankin (L : ℕ) (X s : ℝ)
    (hL : 1 ≤ L) (hX : 0 ≤ X) (hs : 0 ≤ s) :
    ((predecessorFiber L X).ncard : ℝ) ≤
      X ^ s * Real.exp (∑ d ∈ L.divisors, (d : ℝ) ^ (-s)) := by
  calc
    _ ≤ X ^ s * ∏ p ∈ shiftedPrimePool L, (1 + (p : ℝ) ^ (-s)) :=
      predecessorFiber_card_le_prime_product L X s hL hX hs
    _ ≤ X ^ s * Real.exp (∑ p ∈ shiftedPrimePool L, (p : ℝ) ^ (-s)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hX _)
      exact Real.prod_one_add_le_exp_sum _ (fun p ↦ Real.rpow_nonneg (Nat.cast_nonneg p) _)
    _ ≤ X ^ s * Real.exp (∑ d ∈ L.divisors, (d : ℝ) ^ (-s)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hX _)
      exact Real.exp_le_exp.mpr (shiftedPrime_sum_le_divisor_sum L s hL hs)

/-- For a prime, its Carmichael exponent is its predecessor. -/
theorem lambda_prime {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.carmichael p = p - 1 := by
  by_cases hp2 : p = 2
  · subst p
    have h := ArithmeticFunction.carmichael_two_pow_of_le_two (n := 1) (by norm_num)
    simpa using h
  · have h := ArithmeticFunction.carmichael_pow_of_prime_ne_two 1 hp hp2
    simpa [Nat.totient_prime hp] using h

/-- For squarefree integers the predecessor conditions are exactly `λ(n) ∣ L`. -/
theorem predecessor_iff_lambda {n L : ℕ} (hsq : Squarefree n) :
    (∀ p : ℕ, p.Prime → p ∣ n → p - 1 ∣ L) ↔
      ArithmeticFunction.carmichael n ∣ L := by
  constructor
  · intro hpred
    let : NeZero n := ⟨hsq.ne_zero⟩
    rw [ArithmeticFunction.carmichael_factorization]
    apply Finset.lcm_dvd
    intro p hp
    obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
    rw [Nat.factorization_eq_one_of_squarefree hsq hprime hdiv, pow_one, lambda_prime hprime]
    exact hpred p hprime hdiv
  · intro hlam p hp hpn
    rw [← lambda_prime hp]
    exact (ArithmeticFunction.carmichael_dvd hpn).trans hlam

theorem lambdaFiber_eq_predecessorFiber (L : ℕ) (X : ℝ) :
    lambdaFiber L X = predecessorFiber L X := by
  ext n
  simp only [lambdaFiber, predecessorFiber, Set.mem_ofPred_eq]
  exact and_congr_right fun hsq ↦ and_congr_right fun _ ↦ (predecessor_iff_lambda hsq).symm

theorem lambdaFiber_finite (L : ℕ) (X : ℝ) : (lambdaFiber L X).Finite := by
  rw [lambdaFiber_eq_predecessorFiber]
  exact predecessorFiber_finite L X

/-- A `Finset` representation of the squarefree lambda fiber. -/
noncomputable def lambdaFiberFinset (L : ℕ) (X : ℝ) : Finset ℕ :=
  (lambdaFiber_finite L X).toFinset

theorem mem_lambdaFiberFinset {L n : ℕ} {X : ℝ} :
    n ∈ lambdaFiberFinset L X ↔
      Squarefree n ∧ (n : ℝ) ≤ X ∧ ArithmeticFunction.carmichael n ∣ L := by
  simp [lambdaFiberFinset, lambdaFiber]

theorem lambdaFiberFinset_card (L : ℕ) (X : ℝ) :
    (lambdaFiberFinset L X).card = (lambdaFiber L X).ncard := by
  exact (Set.ncard_eq_toFinset_card (lambdaFiber L X) (lambdaFiber_finite L X)).symm

/-- The unit belongs to every fiber whenever it lies under the cutoff. -/
theorem one_mem_lambdaFiber (L : ℕ) (X : ℝ) (hX : 1 ≤ X) : 1 ∈ lambdaFiber L X := by
  rw [lambdaFiber_eq_predecessorFiber]
  change Squarefree (1 : ℕ) ∧ ((1 : ℕ) : ℝ) ≤ X ∧
    ∀ p : ℕ, p.Prime → p ∣ 1 → p - 1 ∣ L
  refine ⟨squarefree_one, by simpa using hX, ?_⟩
  intro p hp hd
  exact (hp.not_dvd_one hd).elim

/-- In particular, for `X ≥ 1` the cardinality is positive (not an infinite-set
`ncard` default). -/
theorem lambdaFiber_ncard_pos (L : ℕ) (X : ℝ) (hX : 1 ≤ X) :
    0 < (lambdaFiber L X).ncard := by
  exact (Set.ncard_pos (lambdaFiber_finite L X)).mpr ⟨1, one_mem_lambdaFiber L X hX⟩

/-- The same finite bound stated directly for the squarefree Carmichael-λ fiber. -/
theorem lambdaFiber_rankin (L : ℕ) (X s : ℝ)
    (hL : 1 ≤ L) (hX : 0 ≤ X) (hs : 0 ≤ s) :
    ((lambdaFiber L X).ncard : ℝ) ≤
      X ^ s * Real.exp (∑ d ∈ L.divisors, (d : ℝ) ^ (-s)) := by
  rw [lambdaFiber_eq_predecessorFiber]
  exact predecessorFiber_rankin L X s hL hX hs

/-- Finset-cardinality form of the Rankin bound. -/
theorem lambdaFiberFinset_rankin (L : ℕ) (X s : ℝ)
    (hL : 1 ≤ L) (hX : 0 ≤ X) (hs : 0 ≤ s) :
    ((lambdaFiberFinset L X).card : ℝ) ≤
      X ^ s * Real.exp (∑ d ∈ L.divisors, (d : ℝ) ^ (-s)) := by
  rw [lambdaFiberFinset_card]
  exact lambdaFiber_rankin L X s hL hX hs

/-- The completely multiplicative weight, normalized to vanish at zero as an
arithmetic function.  The value at zero never contributes to a divisor sum. -/
noncomputable def divisorWeight (s : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n = 0 then 0 else (n : ℝ) ^ (-s), by simp⟩

theorem divisorWeight_apply (s : ℝ) {n : ℕ} (hn : n ≠ 0) :
    divisorWeight s n = (n : ℝ) ^ (-s) := by
  simp [divisorWeight, hn]

theorem divisorWeight_multiplicative (s : ℝ) : (divisorWeight s).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  constructor
  · simp [divisorWeight]
  · intro m n hm hn hcop
    rw [divisorWeight_apply s (mul_ne_zero hm hn), divisorWeight_apply s hm,
      divisorWeight_apply s hn, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]

/-- The divisor sum is the Dirichlet convolution of zeta with the weight. -/
noncomputable def divisorSumAF (s : ℝ) : ArithmeticFunction ℝ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * divisorWeight s

theorem divisorSumAF_apply (s : ℝ) (n : ℕ) :
    divisorSumAF s n = ∑ d ∈ n.divisors, (d : ℝ) ^ (-s) := by
  rw [divisorSumAF, ArithmeticFunction.coe_zeta_mul_apply]
  apply Finset.sum_congr rfl
  intro d hd
  exact divisorWeight_apply s (Nat.pos_of_mem_divisors hd).ne'

theorem divisorSumAF_multiplicative (s : ℝ) : (divisorSumAF s).IsMultiplicative := by
  exact ArithmeticFunction.isMultiplicative_zeta.natCast.mul (divisorWeight_multiplicative s)

/-- The prime-power local factor is the finite geometric series. -/
theorem divisorSumAF_prime_pow (s : ℝ) {q : ℕ} (hq : q.Prime) (k : ℕ) :
    divisorSumAF s (q ^ k) =
      ∑ j ∈ Finset.range (k + 1), ((q : ℝ) ^ (-s)) ^ j := by
  rw [divisorSumAF_apply, Nat.sum_divisors_prime_pow hq]
  apply Finset.sum_congr rfl
  intro j hj
  simpa only [Nat.cast_pow] using
    (Real.rpow_pow_comm (Nat.cast_nonneg q) (-s) j).symm

/-- The divisor Dirichlet polynomial factors over prime powers of `L`. -/
theorem divisor_sum_eq_euler (L : ℕ) (s : ℝ) (hL : L ≠ 0) :
    (∑ d ∈ L.divisors, (d : ℝ) ^ (-s)) =
      ∏ q ∈ L.primeFactors,
        ∑ j ∈ Finset.range (L.factorization q + 1), ((q : ℝ) ^ (-s)) ^ j := by
  calc
    _ = divisorSumAF s L := (divisorSumAF_apply s L).symm
    _ = L.factorization.prod (fun q k ↦ divisorSumAF s (q ^ k)) :=
      (divisorSumAF_multiplicative s).multiplicative_factorization _ hL
    _ = _ := by
      apply Finset.prod_congr (Nat.support_factorization L)
      intro q hq
      exact divisorSumAF_prime_pow s (Nat.prime_of_mem_primeFactors hq) _

/-- Uniform estimate for finite geometric series when `0 ≤ u ≤ 3/4`. -/
theorem geometric_sum_le_one_add_four_mul (u : ℝ) (hu : 0 ≤ u) (hu34 : u ≤ 3 / 4)
    (m : ℕ) : (∑ j ∈ Finset.range m, u ^ j) ≤ 1 + 4 * u := by
  induction m with
  | zero => simp; linarith
  | succ m ih =>
    have hsum : (∑ j ∈ Finset.range m, u ^ (j + 1)) =
        u * ∑ j ∈ Finset.range m, u ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      exact pow_succ' u j
    rw [Finset.sum_range_succ']
    change (∑ j ∈ Finset.range m, u ^ (j + 1)) + u ^ 0 ≤ 1 + 4 * u
    rw [hsum, pow_zero]
    have hmul := mul_le_mul_of_nonneg_left ih hu
    have hquad := mul_nonneg hu (show 0 ≤ 3 - 4 * u by linarith)
    nlinarith

/-- The corresponding logarithmic estimate, on the full interval `0 ≤ u ≤ 3/4`.
The Euler proof instead uses the direct finite-geometric estimate above. -/
theorem neg_log_one_sub_le_four_mul (u : ℝ) (hu : 0 ≤ u) (hu34 : u ≤ 3 / 4) :
    -Real.log (1 - u) ≤ 4 * u := by
  have hden : 0 < 1 - u := by linarith
  have hrecip : (1 - u)⁻¹ ≤ 1 + 4 * u := by
    apply (inv_le_iff_one_le_mul₀ hden).mpr
    nlinarith [mul_nonneg hu (show 0 ≤ 3 - 4 * u by linarith)]
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hden)
  rw [Real.log_inv] at hlog
  linarith

/-- For `s ≥ 1/2` each prime weight is at most `3/4`. -/
theorem prime_rpow_le_three_quarters {q : ℕ} (hq : q.Prime) (s : ℝ)
    (hs : (1 / 2 : ℝ) ≤ s) : (q : ℝ) ^ (-s) ≤ 3 / 4 := by
  let u : ℝ := (q : ℝ) ^ (-s)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hqpos : (0 : ℝ) < q := by linarith
  have hu : 0 ≤ u := Real.rpow_nonneg hqpos.le _
  have hinv : (q : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
    calc
      (q : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := (inv_le_inv₀ hqpos (by norm_num)).2 hq2
      _ = (1 / 2 : ℝ) := by norm_num
  have hsquare : u ^ 2 ≤ (1 / 2 : ℝ) := by
    calc
      u ^ 2 = (q : ℝ) ^ ((-s) + (-s)) := by
        dsimp [u]
        rw [Real.rpow_add hqpos]
        ring
      _ ≤ (q : ℝ) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = (q : ℝ)⁻¹ := by rw [Real.rpow_neg hqpos.le, Real.rpow_one]
      _ ≤ (1 / 2 : ℝ) := hinv
  change u ≤ 3 / 4
  nlinarith [sq_nonneg (u - (3 / 4 : ℝ))]

/-- In particular, the logarithmic inequality holds on the frequently used
interval `0 ≤ u ≤ 2^(-3/4)`. -/
theorem neg_log_one_sub_le_four_mul_at_two (u : ℝ) (hu : 0 ≤ u)
    (hu2 : u ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ))) :
    -Real.log (1 - u) ≤ 4 * u := by
  have htwo : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 3 / 4 := by
    simpa only [Nat.cast_ofNat] using
      prime_rpow_le_three_quarters Nat.prime_two (3 / 4) (by norm_num)
  exact neg_log_one_sub_le_four_mul u hu (hu2.trans htwo)

/-- A divisor Euler bound, valid for all `s ≥ 1/2` with the explicit constant
`4`.  This is stronger than the requested range `3/4 ≤ s ≤ 1`. -/
theorem divisor_sum_le_exp_primeFactors (L : ℕ) (s : ℝ) (hL : 1 ≤ L)
    (hs : (1 / 2 : ℝ) ≤ s) :
    (∑ d ∈ L.divisors, (d : ℝ) ^ (-s)) ≤
      Real.exp (4 * ∑ q ∈ L.primeFactors, (q : ℝ) ^ (-s)) := by
  rw [divisor_sum_eq_euler L s (by omega)]
  calc
    _ ≤ ∏ q ∈ L.primeFactors, (1 + 4 * (q : ℝ) ^ (-s)) := by
      apply Finset.prod_le_prod
      · intro q hq
        apply Finset.sum_nonneg
        intro j hj
        exact pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg q) _) _
      · intro q hq
        exact geometric_sum_le_one_add_four_mul _
          (Real.rpow_nonneg (Nat.cast_nonneg q) _)
          (prime_rpow_le_three_quarters (Nat.prime_of_mem_primeFactors hq) s hs) _
    _ ≤ Real.exp (∑ q ∈ L.primeFactors, 4 * (q : ℝ) ^ (-s)) := by
      apply Real.prod_one_add_le_exp_sum
      intro q
      positivity
    _ = Real.exp (4 * ∑ q ∈ L.primeFactors, (q : ℝ) ^ (-s)) := by
      rw [Finset.mul_sum]

/-- The same estimate with the prime sum written explicitly as a filter on
`L.divisors`, i.e. over exactly the primes dividing `L`. -/
theorem divisor_sum_le_exp_prime_divisors (L : ℕ) (s : ℝ) (hL : 1 ≤ L)
    (hs : (1 / 2 : ℝ) ≤ s) :
    (∑ d ∈ L.divisors, (d : ℝ) ^ (-s)) ≤
      Real.exp (4 * ∑ q ∈ L.divisors.filter Nat.Prime, (q : ℝ) ^ (-s)) := by
  simpa only [Nat.primeFactors_eq_to_filter_divisors_prime] using
    divisor_sum_le_exp_primeFactors L s hL hs

/-- Combining the Rankin and divisor Euler bounds gives a double-exponential
prime-factor bound for the squarefree Carmichael-λ fiber. -/
theorem lambdaFiber_rankin_euler (L : ℕ) (X s : ℝ)
    (hL : 1 ≤ L) (hX : 0 ≤ X) (hs : (1 / 2 : ℝ) ≤ s) :
    ((lambdaFiber L X).ncard : ℝ) ≤
      X ^ s * Real.exp (Real.exp (4 * ∑ q ∈ L.primeFactors, (q : ℝ) ^ (-s))) := by
  calc
    _ ≤ X ^ s * Real.exp (∑ d ∈ L.divisors, (d : ℝ) ^ (-s)) :=
      lambdaFiber_rankin L X s hL hX (by linarith)
    _ ≤ X ^ s * Real.exp (Real.exp (4 * ∑ q ∈ L.primeFactors, (q : ℝ) ^ (-s))) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hX _)
      exact Real.exp_le_exp.mpr (divisor_sum_le_exp_primeFactors L s hL hs)

/-- A prime-factor cutoff reduces the weighted sum to a reciprocal-prime sum.
This is the interface for a Chebyshev–Mertens bound, without importing any
conjectural module. -/
theorem primeFactors_weight_le_cutoff_reciprocals (L : ℕ) (z s : ℝ)
    (hz : 0 ≤ z) (hs : s ≤ 1)
    (hcut : ∀ q ∈ L.primeFactors, (q : ℝ) ≤ z) :
    (∑ q ∈ L.primeFactors, (q : ℝ) ^ (-s)) ≤
      z ^ (1 - s) * ∑ q ∈ Nat.primesLE ⌊z⌋₊, (q : ℝ)⁻¹ := by
  have hsub : L.primeFactors ⊆ Nat.primesLE ⌊z⌋₊ := by
    intro q hq
    exact Nat.mem_primesLE.mpr
      ⟨Nat.le_floor (hcut q hq), Nat.prime_of_mem_primeFactors hq⟩
  calc
    (∑ q ∈ L.primeFactors, (q : ℝ) ^ (-s)) ≤
        ∑ q ∈ L.primeFactors, z ^ (1 - s) * (q : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro q hq
      have hqpos : (0 : ℝ) < q := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos
      have hpow : (q : ℝ) ^ (1 - s) ≤ z ^ (1 - s) :=
        Real.rpow_le_rpow hqpos.le (hcut q hq) (by linarith)
      calc
        (q : ℝ) ^ (-s) = (q : ℝ) ^ (1 - s) * (q : ℝ)⁻¹ := by
          rw [show -s = (1 - s) - 1 by ring, Real.rpow_sub hqpos,
            Real.rpow_one, div_eq_mul_inv]
        _ ≤ z ^ (1 - s) * (q : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hqpos.le)
    _ = z ^ (1 - s) * ∑ q ∈ L.primeFactors, (q : ℝ)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ z ^ (1 - s) * ∑ q ∈ Nat.primesLE ⌊z⌋₊, (q : ℝ)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hz _)
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro q hq hnot
      positivity

/-- Given a reciprocal-prime upper bound at `z`, the divisor sum has the stated
explicit cutoff bound. -/
theorem divisor_sum_le_exp_of_prime_cutoff (L : ℕ) (z s B : ℝ)
    (hL : 1 ≤ L) (hz : 0 ≤ z) (hslo : (1 / 2 : ℝ) ≤ s) (hshi : s ≤ 1)
    (hcut : ∀ q ∈ L.primeFactors, (q : ℝ) ≤ z)
    (hrec : (∑ q ∈ Nat.primesLE ⌊z⌋₊, (q : ℝ)⁻¹) ≤ B) :
    (∑ d ∈ L.divisors, (d : ℝ) ^ (-s)) ≤
      Real.exp (4 * (z ^ (1 - s) * B)) := by
  calc
    _ ≤ Real.exp (4 * ∑ q ∈ L.primeFactors, (q : ℝ) ^ (-s)) :=
      divisor_sum_le_exp_primeFactors L s hL hslo
    _ ≤ Real.exp (4 * (z ^ (1 - s) * B)) := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (primeFactors_weight_le_cutoff_reciprocals L z s hz hshi hcut).trans
        (mul_le_mul_of_nonneg_left hrec (Real.rpow_nonneg hz _))

/-- Rankin bound after inserting any certified reciprocal-prime cutoff estimate. -/
theorem lambdaFiber_rankin_of_prime_cutoff (L : ℕ) (X z s B : ℝ)
    (hL : 1 ≤ L) (hX : 0 ≤ X) (hz : 0 ≤ z)
    (hslo : (1 / 2 : ℝ) ≤ s) (hshi : s ≤ 1)
    (hcut : ∀ q ∈ L.primeFactors, (q : ℝ) ≤ z)
    (hrec : (∑ q ∈ Nat.primesLE ⌊z⌋₊, (q : ℝ)⁻¹) ≤ B) :
    ((lambdaFiber L X).ncard : ℝ) ≤
      X ^ s * Real.exp (Real.exp (4 * (z ^ (1 - s) * B))) := by
  calc
    _ ≤ X ^ s * Real.exp (∑ d ∈ L.divisors, (d : ℝ) ^ (-s)) :=
      lambdaFiber_rankin L X s hL hX (by linarith)
    _ ≤ X ^ s * Real.exp (Real.exp (4 * (z ^ (1 - s) * B))) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hX _)
      exact Real.exp_le_exp.mpr
        (divisor_sum_le_exp_of_prime_cutoff L z s B hL hz hslo hshi hcut hrec)

-- Audit the exported estimates and their key arithmetic/analytic ingredients.
#print axioms predecessorFiber_finite
#print axioms predecessor_injOn
#print axioms predecessor_image_subset_divisors
#print axioms predecessorFiber_rankin
#print axioms predecessor_iff_lambda
#print axioms lambdaFiber_finite
#print axioms lambdaFiber_ncard_pos
#print axioms lambdaFiber_rankin
#print axioms lambdaFiberFinset_rankin
#print axioms divisor_sum_eq_euler
#print axioms geometric_sum_le_one_add_four_mul
#print axioms neg_log_one_sub_le_four_mul
#print axioms prime_rpow_le_three_quarters
#print axioms neg_log_one_sub_le_four_mul_at_two
#print axioms divisor_sum_le_exp_primeFactors
#print axioms divisor_sum_le_exp_prime_divisors
#print axioms lambdaFiber_rankin_euler
#print axioms primeFactors_weight_le_cutoff_reciprocals
#print axioms divisor_sum_le_exp_of_prime_cutoff
#print axioms lambdaFiber_rankin_of_prime_cutoff

end Erdos1057LambdaFiber
