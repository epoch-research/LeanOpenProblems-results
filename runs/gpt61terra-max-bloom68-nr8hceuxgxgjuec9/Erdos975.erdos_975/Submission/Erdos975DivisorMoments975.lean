import Submission.Erdos975Landreau975

/-!
# Divisor moments via generalized divisor coefficients

The pointwise bound `τ(n)^j ≤ τ_{2^j}(n)` and the inequality
`∑_{n≤N} τ_k(n)/n ≤ H_N^k` give a completely elementary logarithmic
moment estimate.  No estimate on primes or Mertens' theorem is needed.
-/

open Finset ArithmeticFunction
namespace Erdos975DivisorMoments975

open Erdos975Landreau975

/-- The `k`-fold Dirichlet convolution of the constant-one arithmetic function. -/
def divisorCoeff (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k

/-- Convolution, restricted to a prime power, is ordinary exponent convolution. -/
lemma convolution_prime_power (f g : ArithmeticFunction ℕ) (p e : ℕ) (hp : p.Prime) :
    (f * g) (p ^ e) = ∑ i ∈ range (e + 1), f (p ^ i) * g (p ^ (e - i)) := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * g b), Nat.sum_divisors_prime_pow hp]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.pow_div (by simpa using Finset.mem_range.mp hi) hp.pos]

/-- Local divisor-moment majorant. -/
theorem prime_power_moment_le (j p e : ℕ) (hp : p.Prime) :
    (e + 1) ^ j ≤ divisorCoeff (2 ^ j) (p ^ e) := by
  induction j generalizing e with
  | zero =>
      simp [divisorCoeff, ArithmeticFunction.zeta_apply, hp.ne_zero]
  | succ j ih =>
      have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; omega
      change (e + 1) ^ (j + 1) ≤ (ArithmeticFunction.zeta ^ (2 ^ (j + 1))) (p ^ e)
      rw [h2, show (ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (2 ^ j + 2 ^ j) =
        (ArithmeticFunction.zeta ^ (2 ^ j)) * (ArithmeticFunction.zeta ^ (2 ^ j)) by rw [pow_add]]
      rw [convolution_prime_power _ _ _ _ hp]
      have hlocal : ∀ i ∈ range (e + 1), (e + 1) ^ j ≤
          (i + 1) ^ j * (e - i + 1) ^ j := by
        intro i hi
        have hie : i ≤ e := by simpa using hi
        have hbase : e + 1 ≤ (i + 1) * (e - i + 1) := by
          have heq : e - i + i = e := Nat.sub_add_cancel hie
          nlinarith
        simpa [mul_pow] using Nat.pow_le_pow_left hbase j
      calc
        (e + 1) ^ (j + 1) = ∑ _i ∈ range (e + 1), (e + 1) ^ j := by
          simp [pow_succ, Nat.mul_comm]
        _ ≤ ∑ i ∈ range (e + 1), (i + 1) ^ j * (e - i + 1) ^ j :=
          Finset.sum_le_sum hlocal
        _ ≤ ∑ i ∈ range (e + 1),
            (ArithmeticFunction.zeta ^ 2 ^ j) (p ^ i) *
              (ArithmeticFunction.zeta ^ 2 ^ j) (p ^ (e - i)) := by
          apply Finset.sum_le_sum
          intro i hi
          exact Nat.mul_le_mul (by simpa [divisorCoeff] using ih (e := i))
            (by simpa [divisorCoeff] using ih (e := e - i))

/-- Every power of `τ` is pointwise bounded by a generalized divisor function. -/
theorem tau_pow_le_divisorCoeff (j n : ℕ) (hn : n ≠ 0) :
    (tau n) ^ j ≤ divisorCoeff (2 ^ j) n := by
  have hmult : (divisorCoeff (2 ^ j)).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.pow
  rw [hmult.multiplicative_factorization _ hn]
  simp only [Finsupp.prod, Nat.support_factorization]
  rw [tau, Nat.card_divisors hn, ← Finset.prod_pow]
  apply Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _)
  intro p hp
  exact prime_power_moment_le j p (n.factorization p) (Nat.prime_of_mem_primeFactors hp)

/-- The reciprocal-weighted mass of an arithmetic function up to `N`. -/
noncomputable def harmonicMass (f : ArithmeticFunction ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, (f n : ℝ) / (n : ℝ)

/-- Nonnegative Dirichlet convolution is submultiplicative for harmonic mass. -/
theorem harmonicMass_mul_le (f g : ArithmeticFunction ℕ) (N : ℕ) :
    harmonicMass (f * g) N ≤ harmonicMass f N * harmonicMass g N := by
  classical
  let S : Finset ℕ := Ioc 0 N
  let T := S.sigma (fun n ↦ n.divisorsAntidiagonal)
  let U : Finset (ℕ × ℕ) := (S ×ˢ S).filter (fun ab ↦ ab.1 * ab.2 ≤ N)
  have hsum : harmonicMass (f * g) N =
      ∑ ab ∈ U, ((f ab.1 : ℝ) / ab.1) * ((g ab.2 : ℝ) / ab.2) := by
    unfold harmonicMass
    simp only [ArithmeticFunction.mul_apply, Nat.cast_sum, Nat.cast_mul, Finset.sum_div]
    change (∑ n ∈ S, ∑ ab ∈ n.divisorsAntidiagonal,
      ((f ab.1 : ℝ) * g ab.2) / n) = _
    rw [Finset.sum_sigma']
    change (∑ t ∈ T, ((f t.2.1 : ℝ) * g t.2.2) / t.1) = _
    apply Finset.sum_bij (fun t _ ↦ t.2)
    · rintro ⟨n, a, b⟩ ht
      have ht' := Finset.mem_sigma.mp ht
      have hn := Finset.mem_Ioc.mp ht'.1
      have hab := Nat.mem_divisorsAntidiagonal.mp ht'.2
      have ha : 0 < a := by
        rcases Nat.eq_zero_or_pos a with hz | hp
        · simp [hz] at hab
          exact (hab.2 hab.1.symm).elim
        · exact hp
      have hb : 0 < b := by
        rcases Nat.eq_zero_or_pos b with hz | hp
        · simp [hz] at hab
          exact (hab.2 hab.1.symm).elim
        · exact hp
      have haN : a ≤ N := by nlinarith [hab.1]
      have hbN : b ≤ N := by nlinarith [hab.1]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Ioc.mpr ⟨ha, haN⟩, Finset.mem_Ioc.mpr ⟨hb, hbN⟩⟩, by
          simpa [hab.1] using hn.2⟩
    · rintro ⟨n, a, b⟩ ht ⟨m, c, d⟩ hu heq
      have h1 := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp ht).2).1
      have h2 := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hu).2).1
      change a * b = n at h1
      change c * d = m at h2
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have hnm : n = m := by omega
      cases hnm
      rfl
    · rintro ⟨a, b⟩ hu
      have hu' := Finset.mem_filter.mp hu
      have ha := Finset.mem_Ioc.mp (Finset.mem_product.mp hu'.1).1
      have hb := Finset.mem_Ioc.mp (Finset.mem_product.mp hu'.1).2
      have hprod : 0 < a * b := Nat.mul_pos ha.1 hb.1
      have habN : a * b ≤ N := by simpa using hu'.2
      refine ⟨⟨a * b, (a, b)⟩, ?_, rfl⟩
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Ioc.mpr ⟨hprod, habN⟩,
        Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hprod.ne'⟩⟩
    · rintro ⟨n, a, b⟩ ht
      have h := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp ht).2).1
      rw [← h]
      push_cast
      ring
  rw [hsum]
  calc
    _ ≤ ∑ ab ∈ S ×ˢ S, ((f ab.1 : ℝ) / ab.1) * ((g ab.2 : ℝ) / ab.2) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro ab _ _
      positivity
    _ = harmonicMass f N * harmonicMass g N := by
      rw [Finset.sum_product]
      unfold harmonicMass
      rw [Finset.sum_mul_sum]

/-- The mass of the convolution identity is one once the cutoff is positive. -/
lemma harmonicMass_one (N : ℕ) (hN : 1 ≤ N) :
    harmonicMass (1 : ArithmeticFunction ℕ) N = 1 := by
  unfold harmonicMass
  have hone : 1 ∈ Ioc 0 N := Finset.mem_Ioc.mpr ⟨by omega, hN⟩
  rw [Finset.sum_eq_single_of_mem 1 hone]
  · simp
  · intro n hn hne
    simp [hne]

/-- The harmonic mass of the constant-one arithmetic function is `H_N`. -/
lemma harmonicMass_zeta (N : ℕ) :
    harmonicMass ArithmeticFunction.zeta N = (harmonic N : ℝ) := by
  unfold harmonicMass
  rw [harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  have heq : Ioc 0 N = Icc 1 N := by ext n; simp only [mem_Ioc, mem_Icc]; omega
  rw [heq]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  simp [ArithmeticFunction.zeta_apply, hn0, one_div]

/-- Harmonic mass of the `k`-fold divisor coefficient is at most `H_N^k`. -/
theorem divisorCoeff_harmonicMass_le (k N : ℕ) (hN : 1 ≤ N) :
    harmonicMass (divisorCoeff k) N ≤ (harmonic N : ℝ) ^ k := by
  have hH : (0 : ℝ) ≤ (harmonic N : ℝ) := by
    exact_mod_cast (harmonic_pos (by omega : N ≠ 0)).le
  induction k with
  | zero => simp [divisorCoeff, harmonicMass_one N hN]
  | succ k ih =>
      calc
        harmonicMass (divisorCoeff (k + 1)) N =
            harmonicMass (divisorCoeff k * ArithmeticFunction.zeta) N := by simp [divisorCoeff, pow_succ]
        _ ≤ harmonicMass (divisorCoeff k) N * harmonicMass ArithmeticFunction.zeta N :=
          harmonicMass_mul_le _ _ _
        _ ≤ (harmonic N : ℝ) ^ k * (harmonic N : ℝ) := by
          rw [harmonicMass_zeta]
          gcongr
        _ = (harmonic N : ℝ) ^ (k + 1) := (pow_succ _ _).symm

/-- Explicit logarithmic bound for every fixed harmonic divisor moment. -/
theorem harmonic_tau_moment_le (j N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Ioc 0 N, ((tau n) ^ j : ℝ) / (n : ℝ)) ≤
      (1 + Real.log (N : ℝ)) ^ (2 ^ j) := by
  have hcomp : (∑ n ∈ Ioc 0 N, ((tau n) ^ j : ℝ) / (n : ℝ)) ≤
      harmonicMass (divisorCoeff (2 ^ j)) N := by
    unfold harmonicMass
    apply Finset.sum_le_sum
    intro n hn
    have hn0 : n ≠ 0 := (mem_Ioc.mp hn).1.ne'
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast tau_pow_le_divisorCoeff j n hn0
  calc
    _ ≤ harmonicMass (divisorCoeff (2 ^ j)) N := hcomp
    _ ≤ (harmonic N : ℝ) ^ (2 ^ j) := divisorCoeff_harmonicMass_le _ _ hN
    _ ≤ (1 + Real.log (N : ℝ)) ^ (2 ^ j) := by
      exact pow_le_pow_left₀ (by exact_mod_cast (harmonic_pos (by omega : N ≠ 0)).le)
        (harmonic_le_one_add_log N) _

#print axioms prime_power_moment_le
#print axioms tau_pow_le_divisorCoeff
#print axioms harmonicMass_mul_le
#print axioms divisorCoeff_harmonicMass_le
#print axioms harmonic_tau_moment_le

end Erdos975DivisorMoments975
