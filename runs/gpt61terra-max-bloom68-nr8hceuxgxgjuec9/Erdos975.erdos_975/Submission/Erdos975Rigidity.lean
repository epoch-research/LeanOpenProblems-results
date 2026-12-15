import FormalConjecturesUtil
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Finite-difference rigidity for prime value-congruences

The primorial comparison is stated as a hypothesis: the prime-number-theorem
and polynomial-growth arguments used to establish it are not formalized here.
These lemmas are independent of the admitted Erdős 975 declarations.
-/

open Finset Function Nat Polynomial
open fwdDiff

namespace Erdos975Rigidity


/-- Frobenius identity for the prime-th forward difference. -/
theorem prime_forward_zmod (p : ℕ) (hp : p.Prime) (g : ℕ → ZMod p) (n : ℕ) :
    ((fwdDiff (1 : ℕ))^[p] g) n = g (n+p) - g n := by
  let : Fact p.Prime := ⟨hp⟩
  rw [fwdDiff_iter_eq_sum_shift]
  rw [← Nat.Ico_zero_eq_range, Finset.Ico_add_one_right_eq_Icc,
    Finset.Icc_eq_cons_Ico (Nat.zero_le p)]
  simp only [Finset.sum_cons]
  rw [Finset.Ico_eq_cons_Ioo hp.pos]
  simp only [Finset.sum_cons]
  have hmid : (∑ k ∈ Ioo 0 p,
      ((-1 : ℤ) ^ (p-k) * (p.choose k : ℤ)) • g (n + k • (1 : ℕ))) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_Ioo.mp hk
    have hdvd : (p : ℤ) ∣ (p.choose k : ℤ) := by
      exact_mod_cast hp.dvd_choose_self (by omega) hk'.2
    have hz : ((p.choose k : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd
    have hz' : (p.choose k : ZMod p) = 0 := by simpa using hz
    simp [zsmul_eq_mul, Int.cast_mul, hz']
  rw [hmid]
  have hneg : (-1 : ZMod p) ^ p = -1 := neg_one_pow_expChar (ZMod p) p
  simp [zsmul_eq_mul, Int.cast_pow, hneg, sub_eq_add_neg]

/-- Casting forward differences commutes with every iterate. -/
theorem cast_fwd_iter (m k : ℕ) (F : ℕ → ℤ) (n : ℕ) :
    (((fwdDiff (1 : ℕ))^[k] F) n : ZMod m) =
      ((fwdDiff (1 : ℕ))^[k] (fun n ↦ (F n : ZMod m))) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [fwdDiff, Int.cast_sub, ih]

/-- A function preserving values modulo a prime has prime-divisible
prime-th forward differences at every index. -/
theorem prime_dvd_own_diff (p : ℕ) (hp : p.Prime) (F : ℕ → ℤ)
    (hF : ∀ n, (p : ℤ) ∣ F (n+p) - F n) (n : ℕ) :
    (p : ℤ) ∣ ((fwdDiff (1 : ℕ))^[p] F) n := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
  rw [cast_fwd_iter, prime_forward_zmod p hp]
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (F (n+p) - F n) p).2 (hF n)
  simpa using h

/-- Further forward differences preserve pointwise divisibility. -/
theorem dvd_fwd_iter (m : ℤ) (F : ℕ → ℤ) (k : ℕ)
    (hF : ∀ n, m ∣ F n) (n : ℕ) : m ∣ ((fwdDiff (1 : ℕ))^[k] F) n := by
  induction k generalizing n with
  | zero => exact hF n
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact dvd_sub (ih (n+1)) (ih n)

/-- Prime congruence preservation forces divisibility of all later differences. -/
theorem prime_dvd_later_diff (p k : ℕ) (hp : p.Prime) (hpk : p ≤ k)
    (F : ℕ → ℤ) (hF : ∀ n, (p : ℤ) ∣ F (n+p) - F n) (n : ℕ) :
    (p : ℤ) ∣ ((fwdDiff (1 : ℕ))^[k] F) n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hpk
  rw [Nat.add_comm p j, Function.iterate_add_apply]
  exact dvd_fwd_iter (p : ℤ) ((fwdDiff (1 : ℕ))^[p] F) j
    (prime_dvd_own_diff p hp F hF) n

/-- Full prime value-congruences force the primorial to divide each Newton coefficient. -/
theorem primorial_dvd_newton (F : ℕ → ℤ)
    (hF : ∀ p : ℕ, p.Prime → ∀ n, (p : ℤ) ∣ F (n+p) - F n) (k : ℕ) :
    (primorial k : ℤ) ∣ ((fwdDiff (1 : ℕ))^[k] F) 0 := by
  rw [Int.natCast_dvd]
  unfold primorial
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.prime
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    apply Int.natCast_dvd.mp
    exact prime_dvd_later_diff p k hp'.2 (by simpa using hp'.1) F (hF p hp'.2) 0

/-- An integer Newton coefficient smaller than its forced primorial divisor is zero. -/
theorem newton_vanishes_of_primorial_bound (F : ℕ → ℤ)
    (hF : ∀ p : ℕ, p.Prime → ∀ n, (p : ℤ) ∣ F (n+p) - F n) (k : ℕ)
    (hbound : (((fwdDiff (1 : ℕ))^[k] F) 0).natAbs < primorial k) :
    ((fwdDiff (1 : ℕ))^[k] F) 0 = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (primorial_dvd_newton F hF k)
  simpa using hbound

/-- Gregory--Newton interpolation, recorded with integer multiplication. -/
theorem newton_interpolation (F : ℕ → ℤ) (n : ℕ) :
    F n = ∑ k ∈ range (n+1), (n.choose k : ℤ) * ((fwdDiff (1 : ℕ))^[k] F) 0 := by
  simpa [nsmul_eq_mul] using shift_eq_sum_fwdDiff_iter (1 : ℕ) F n 0


/-- Eventual vanishing turns the Newton series into a fixed finite sum. -/
theorem finite_newton_interpolation (F : ℕ → ℤ) (N : ℕ)
    (hzero : ∀ k, N ≤ k → ((fwdDiff (1 : ℕ))^[k] F) 0 = 0) (n : ℕ) :
    F n = ∑ k ∈ range N, (n.choose k : ℤ) * ((fwdDiff (1 : ℕ))^[k] F) 0 := by
  let H : ℕ → ℤ := fun k ↦ (n.choose k : ℤ) * ((fwdDiff (1 : ℕ))^[k] F) 0
  have h1 : (∑ k ∈ range (n+1), H k) = ∑ k ∈ range (max N (n+1)), H k := by
    apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
    intro k hk hkn
    have hlt : n < k := by simp only [Finset.mem_range] at hkn; omega
    simp [H, Nat.choose_eq_zero_of_lt hlt]
  have h2 : (∑ k ∈ range N, H k) = ∑ k ∈ range (max N (n+1)), H k := by
    apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
    intro k hk hkn
    have hle : N ≤ k := by simp only [Finset.mem_range] at hkn; omega
    simp [H, hzero k hle]
  calc
    F n = ∑ k ∈ range (n+1), H k := newton_interpolation F n
    _ = ∑ k ∈ range (max N (n+1)), H k := h1
    _ = ∑ k ∈ range N, H k := h2.symm


noncomputable def newtonPolynomial (F : ℕ → ℤ) (N : ℕ) : ℚ[X] :=
  ∑ k ∈ range N, Polynomial.C (((((fwdDiff (1 : ℕ))^[k] F) 0 : ℤ) : ℚ) / (k.factorial : ℚ)) *
    descPochhammer ℚ k

/-- Once the Newton coefficients vanish, the resulting rational polynomial
agrees with the original integer sequence at every natural input. -/
theorem newtonPolynomial_eval (F : ℕ → ℤ) (N : ℕ)
    (hzero : ∀ k, N ≤ k → ((fwdDiff (1 : ℕ))^[k] F) 0 = 0) (n : ℕ) :
    (newtonPolynomial F N).eval (n : ℚ) = F n := by
  have h := finite_newton_interpolation F N hzero n
  have hcast : (F n : ℚ) = ∑ k ∈ range N,
      (n.choose k : ℚ) * ((((fwdDiff (1 : ℕ))^[k] F) 0 : ℤ) : ℚ) := by
    exact_mod_cast h
  rw [hcast]
  simp only [newtonPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Nat.cast_choose_eq_descPochhammer_div ℚ]
  ring

/-- Its degree is at most one less than the truncation index. -/
theorem newtonPolynomial_degree (F : ℕ → ℤ) (N : ℕ) :
    (newtonPolynomial F N).natDegree ≤ N - 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  have h := Polynomial.natDegree_C_mul_le
    (((((fwdDiff (1 : ℕ))^[k] F) 0 : ℤ) : ℚ) / (k.factorial : ℚ)) (descPochhammer ℚ k)
  rw [descPochhammer_natDegree] at h
  have hk' := Finset.mem_range.mp hk
  omega

/-- A conditional algebraic rigidity theorem: a primorial bound on all late
Newton coefficients yields a rational polynomial. -/
theorem polynomial_of_eventual_primorial_bound (F : ℕ → ℤ)
    (hF : ∀ p : ℕ, p.Prime → ∀ n, (p : ℤ) ∣ F (n+p) - F n) (N : ℕ)
    (hbound : ∀ k, N ≤ k → (((fwdDiff (1 : ℕ))^[k] F) 0).natAbs < primorial k) :
    ∃ P : ℚ[X], P.natDegree ≤ N - 1 ∧ ∀ n : ℕ, P.eval (n : ℚ) = F n := by
  have hzero : ∀ k, N ≤ k → ((fwdDiff (1 : ℕ))^[k] F) 0 = 0 := by
    intro k hk
    exact newton_vanishes_of_primorial_bound F hF k (hbound k hk)
  exact ⟨newtonPolynomial F N, newtonPolynomial_degree F N, newtonPolynomial_eval F N hzero⟩


/-- If the Newton series truncates at degree three, prime value-congruences
upgrade its rational polynomial to an integer-coefficient cubic. -/
theorem cubic_integer_polynomial_of_zero_newton (F : ℕ → ℤ)
    (hF : ∀ p : ℕ, p.Prime → ∀ n, (p : ℤ) ∣ F (n+p) - F n)
    (hzero : ∀ k, 4 ≤ k → ((fwdDiff (1 : ℕ))^[k] F) 0 = 0) :
    ∃ P : ℤ[X], P.natDegree ≤ 3 ∧ ∀ n : ℕ, P.eval (n : ℤ) = F n := by
  let a : ℕ → ℤ := fun k ↦ ((fwdDiff (1 : ℕ))^[k] F) 0
  have h2 : (2 : ℤ) ∣ a 2 := by
    have h := primorial_dvd_newton F hF 2
    simpa [a, primorial_two] using h
  have h3 : (6 : ℤ) ∣ a 3 := by
    have h := primorial_dvd_newton F hF 3
    have hp3 : primorial 3 = 6 := by decide
    simpa [a, hp3] using h
  obtain ⟨b2, hb2⟩ := h2
  obtain ⟨b3, hb3⟩ := h3
  let b : ℕ → ℤ := fun k ↦ if k = 0 then a 0 else if k = 1 then a 1
    else if k = 2 then b2 else if k = 3 then b3 else 0
  let P : ℤ[X] := ∑ k ∈ range 4, Polynomial.C (b k) * descPochhammer ℤ k
  refine ⟨P, ?_, ?_⟩
  · dsimp only [P]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro k hk
    have hk' := Finset.mem_range.mp hk
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp; omega)
  · intro n
    have hn := finite_newton_interpolation F 4 hzero n
    have hp2 : (descPochhammer ℤ 2).eval (n : ℤ) = 2 * (n.choose 2 : ℤ) := by
      rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
      norm_num
    have hp3 : (descPochhammer ℤ 3).eval (n : ℤ) = 6 * (n.choose 3 : ℤ) := by
      rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
      norm_num
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hn
    simp only [P, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [b] at *
    rw [hp2, hp3]
    dsimp [a] at *
    rw [hb2, hb3] at hn
    nlinarith



#print axioms prime_forward_zmod
#print axioms cast_fwd_iter
#print axioms prime_dvd_later_diff
#print axioms primorial_dvd_newton
#print axioms newton_vanishes_of_primorial_bound
#print axioms newton_interpolation
#print axioms finite_newton_interpolation
#print axioms newtonPolynomial_eval
#print axioms newtonPolynomial_degree
#print axioms polynomial_of_eventual_primorial_bound
#print axioms cubic_integer_polynomial_of_zero_newton

end Erdos975Rigidity
