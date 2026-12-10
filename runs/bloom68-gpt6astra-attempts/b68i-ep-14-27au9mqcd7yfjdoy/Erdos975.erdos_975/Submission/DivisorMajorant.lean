import Submission.SingularRootBounds

/-!
# Finite ingredients for the Erdős divisor upper bound

These are unconditional finite lemmas, not a conditional version of Erdős 975.
They supply the divisor-factor majorants (without a coprimality assumption),
a global all-prime/all-exponent root bound, and the weighted short-modulus
counting step. The greedy factor decomposition, its logarithmic moment bound,
and the Rankin smooth-tail estimate are not formalized here.

No result about the existence of the normalized divisor-sum limit is asserted.
-/

open Finset
open scoped ArithmeticFunction.sigma

namespace Erdos975.DivisorMajorant

open DivisorReduction PolynomialCongruences

/-- Divisor counting is submultiplicative even when the factors share primes. -/
theorem card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have hsub : (a * b).divisors ⊆
      (a.divisors ×ˢ b.divisors).image (fun p : ℕ × ℕ => p.1 * p.2) := by
    intro d hd
    obtain ⟨u, v, hu, hv, huv⟩ :=
      exists_dvd_and_dvd_of_dvd_mul (Nat.dvd_of_mem_divisors hd)
    exact Finset.mem_image.mpr ⟨(u, v),
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu, ha⟩,
        Nat.mem_divisors.mpr ⟨hv, hb⟩⟩, huv.symm⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (by rw [Finset.card_product]))

/-- The same bound over a finite list of factors. -/
theorem card_divisors_list_prod_le (l : List ℕ) :
    l.prod.divisors.card ≤ (l.map (fun a => a.divisors.card)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simpa only [List.prod_cons, List.map_cons] using
      (card_divisors_mul_le a l.prod).trans (Nat.mul_le_mul_left _ ih)

/-- Prime factors are counted with multiplicity; no squarefree hypothesis is used. -/
theorem card_divisors_le_two_pow_length (m : ℕ) :
    m.divisors.card ≤ 2 ^ m.primeFactorsList.length := by
  by_cases hm : m = 0
  · simp [hm]
  have hprod := card_divisors_list_prod_le m.primeFactorsList
  rw [Nat.prod_primeFactorsList hm] at hprod
  apply hprod.trans
  calc
    (m.primeFactorsList.map (fun a => a.divisors.card)).prod ≤
        (m.primeFactorsList.map (fun _ => 2)).prod := by
      apply List.prod_le_prod'
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactorsList hp
      simpa only [← ArithmeticFunction.sigma_zero_apply, pow_one] using
        (ArithmeticFunction.sigma_zero_apply_prime_pow (i := 1) hprime).le
    _ = 2 ^ m.primeFactorsList.length := by simp

/-- Every divisor of a short factor is a short divisor of the whole value. -/
theorem card_divisors_le_smallCount_mul (a b X : ℕ) (hb : b ≠ 0) (ha : a ≤ X) :
    a.divisors.card ≤ smallCount (a * b) X := by
  apply Finset.card_le_card
  intro d hd
  have ha0 : a ≠ 0 := (Nat.mem_divisors.mp hd).2
  exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨(Nat.dvd_of_mem_divisors hd).trans (dvd_mul_right a b), mul_ne_zero ha0 hb⟩,
    (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) (Nat.dvd_of_mem_divisors hd)).trans ha⟩

/-- At least half the divisors are above `B` when `B² < a`. -/
theorem card_divisors_le_two_mul_above (a B : ℕ) (hB : B * B < a) :
    a.divisors.card ≤ 2 * (a.divisors.filter (fun d => B < d)).card := by
  have hp := pairing_count a B
  rw [overlapCount_eq_zero hB, ArithmeticFunction.sigma_zero_apply, Nat.add_zero] at hp
  have hs := Finset.card_filter_add_card_filter_not (s := a.divisors) (fun d => d ≤ B)
  simp only [not_le] at hs
  dsimp only [smallCount] at hp
  omega

/-- A rough cofactor with at most `r` prime factors costs at most `2^r`.
The factors need not be coprime. -/
theorem short_factor_majorant (a b X r : ℕ) (hb : b ≠ 0) (ha : a ≤ X)
    (hr : b.primeFactorsList.length ≤ r) :
    (a * b).divisors.card ≤ 2 ^ r * smallCount (a * b) X := by
  have ht : b.divisors.card ≤ 2 ^ r :=
    (card_divisors_le_two_pow_length b).trans (Nat.pow_le_pow_right (by decide) hr)
  calc
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := card_divisors_mul_le a b
    _ ≤ smallCount (a * b) X * 2 ^ r := by
      exact Nat.mul_le_mul (card_divisors_le_smallCount_mul a b X hb ha) ht
    _ = _ := Nat.mul_comm _ _

open scoped Classical in
/-- The large-divisor version of the finite majorant. The smoothness predicate
is inherited from `a`; full prime-power multiplicities are retained. -/
theorem smooth_large_factor_majorant (a b B X y r : ℕ)
    (hb : b ≠ 0) (hB : B * B < a) (ha : a ≤ X)
    (hs : ∀ p : ℕ, p.Prime → p ∣ a → p ≤ y)
    (hr : b.primeFactorsList.length ≤ r) :
    (a * b).divisors.card ≤ 2 ^ (r + 1) *
      ((a * b).divisors.filter (fun d => B < d ∧ d ≤ X ∧
        ∀ p : ℕ, p.Prime → p ∣ d → p ≤ y)).card := by
  have ha0 : a ≠ 0 := by omega
  have hsub : (a.divisors.filter (fun d => B < d)) ⊆
      ((a * b).divisors.filter (fun d => B < d ∧ d ≤ X ∧
        ∀ p : ℕ, p.Prime → p ∣ d → p ≤ y)) := by
    intro d hd
    obtain ⟨hd, hBd⟩ := Finset.mem_filter.mp hd
    have hda := Nat.dvd_of_mem_divisors hd
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨hda.trans (dvd_mul_right a b), mul_ne_zero ha0 hb⟩,
      hBd, (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hda).trans ha,
      fun p hp hpd => hs p hp (hpd.trans hda)⟩
  have hlarge := (card_divisors_le_two_mul_above a B hB).trans
    (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
  have ht : b.divisors.card ≤ 2 ^ r :=
    (card_divisors_le_two_pow_length b).trans (Nat.pow_le_pow_right (by decide) hr)
  calc
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := card_divisors_mul_le a b
    _ ≤ (2 * ((a * b).divisors.filter (fun d => B < d ∧ d ≤ X ∧
        ∀ p : ℕ, p.Prime → p ∣ d → p ≤ y)).card) * 2 ^ r := Nat.mul_le_mul hlarge ht
    _ = _ := by ring

/-- A single constant works for every prime and exponent, not merely a separate
constant at each prime. The finite discriminant set is absorbed by a maximum. -/
theorem rootCount_prime_pow_uniform (f : Polynomial ℤ) (hf : Irreducible f)
    (hdeg : 0 < f.natDegree) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ p : ℕ, p.Prime → ∀ k : ℕ, rootCount f (p ^ k) ≤ C := by
  classical
  let bad := (f.leadingCoeff * f.discr).natAbs.primeFactors
  let B : ℕ → ℕ := fun p => if hp : p.Prime then
    Classical.choose (SingularRootBounds.rootCount_prime_pow_uniform_of_irreducible
      f hdeg hf hp) else 0
  refine ⟨max f.natDegree (bad.sup B) + 1, by omega, ?_⟩
  intro p hp k
  by_cases hk : k = 0
  · subst k
    simp only [pow_zero, rootCount_one]
    omega
  have hkpos := Nat.pos_of_ne_zero hk
  by_cases hbad : p ∈ bad
  · have hbound : rootCount f (p ^ k) ≤ B p := by
      simp only [B, dif_pos hp]
      exact Classical.choose_spec
        (SingularRootBounds.rootCount_prime_pow_uniform_of_irreducible f hdeg hf hp) k hkpos
    exact hbound.trans ((Finset.le_sup hbad).trans
      ((le_max_right _ _).trans (Nat.le_succ _)))
  · exact (RootArithmetic.rootCount_prime_pow_le_natDegree_outside_finite_set
      f hf hp hbad hkpos).trans ((le_max_left _ _).trans (Nat.le_succ _))

/-- Weighted short-modulus transfer on any interval of `N` consecutive inputs.
Weights may select any finite family of moduli, including smooth divisors.
There is no assumption about the signs or zeros of the polynomial values. -/
theorem weighted_congruence_sum_le (f : Polynomial ℤ) (a N : ℕ)
    (Q : Finset ℕ) (w : ℕ → ℝ)
    (hQ : ∀ q ∈ Q, 0 < q ∧ q ≤ N) (hw : ∀ q ∈ Q, 0 ≤ w q) :
    (∑ n ∈ Ico a (a + N), ∑ q ∈ Q,
      if (q : ℤ) ∣ f.eval (n : ℤ) then w q else 0) ≤
      2 * (N : ℝ) * ∑ q ∈ Q, w q * (rootCount f q : ℝ) / q := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  obtain ⟨hqpos, hqN⟩ := hQ q hq
  have hqr : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hqNr : (q : ℝ) ≤ N := by exact_mod_cast hqN
  have hrho : (0 : ℝ) ≤ rootCount f q := Nat.cast_nonneg _
  have hcount := (abs_le.mp (intervalCount_sub_le f q a N hqpos)).2
  have hbase : (rootCount f q : ℝ) ≤ (N : ℝ) * rootCount f q / q := by
    apply (le_div_iff₀ hqr).mpr
    nlinarith
  have hc : (intervalCount f q a N : ℝ) ≤ 2 * N * rootCount f q / q := by
    calc
      (intervalCount f q a N : ℝ) ≤ 2 * ((N : ℝ) * rootCount f q / q) := by linarith
      _ = _ := by ring
  have heq : (∑ n ∈ Ico a (a + N),
      if (q : ℤ) ∣ f.eval (n : ℤ) then w q else 0) =
      w q * (intervalCount f q a N : ℝ) := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, intervalCount, mul_comm]
  rw [heq]
  calc
    w q * (intervalCount f q a N : ℝ) ≤
        w q * (2 * N * rootCount f q / q) := mul_le_mul_of_nonneg_left hc (hw q hq)
    _ = _ := by ring


end Erdos975.DivisorMajorant
