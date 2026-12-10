import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Int.NatPrime
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

/-!
# Finite many-shift divisibility

Factorial-scaled interpolation over the integers gives a degree-only multiplier
`k!`, including degree zero. Integral resultant Bézout then gives a constraint
linear in the shift, for positive-degree polynomials. For `X³ + 2` we also prove
the exact three-shift gcd identity, including the bad primes `2` and `3`. These
are finite algebraic statements, not a convergence assertion for Erdős 975.

This file imports only Mathlib.
-/

open Finset Polynomial

namespace Erdos975.ManyShiftDivisibility

/-- The unnormalised interpolation denominator at the node `j`, with nodes
`0, ..., j + t`. -/
lemma prod_sub_nodes (j t : ℕ) :
    (∏ i ∈ (range (j + t + 1)).erase j, ((j : ℤ) - i)) =
      (-1 : ℤ) ^ t * (j.factorial : ℤ) * (t.factorial : ℤ) := by
  induction t with
  | zero =>
    simp only [add_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one]
    rw [range_add_one, erase_insert (Finset.notMem_range_self (n := j)),
      ← descPochhammer_eval_eq_prod_range,
      descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self]
  | succ t ih =>
    have hj : j ≠ j + t + 1 := by omega
    have hi : j + t + 1 ∉ (range (j + t + 1)).erase j := by simp
    rw [show j + (t + 1) + 1 = (j + t + 1) + 1 by omega,
      range_add_one, erase_insert_of_ne hj.symm, prod_insert hi, ih,
      pow_succ, Nat.factorial_succ]
    push_cast
    ring

/-- Clearing the interpolation denominator requires only `k!`. -/
lemma signed_choose_mul_prod_sub_nodes {k j : ℕ} (hj : j ≤ k) :
    ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) *
        (∏ i ∈ (range (k + 1)).erase j, ((j : ℤ) - i)) = (k.factorial : ℤ) := by
  have hp := prod_sub_nodes j (k - j)
  rw [Nat.add_sub_of_le hj] at hp
  rw [hp]
  have hs : (-1 : ℤ) ^ (k - j) * (-1 : ℤ) ^ (k - j) = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    _ = ((-1 : ℤ) ^ (k - j) * (-1 : ℤ) ^ (k - j)) *
        ((k.choose j : ℤ) * (j.factorial : ℤ) * ((k - j).factorial : ℤ)) := by ring
    _ = (k.factorial : ℤ) := by
      rw [hs, one_mul]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj

/-- An integral Lagrange basis with value `k!` at its own node. -/
noncomputable def factorialBasis (k j : ℕ) : ℤ[X] :=
  C ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) *
    ∏ i ∈ (range (k + 1)).erase j, (X - C (i : ℤ))

lemma eval_factorialBasis_self {k j : ℕ} (hj : j ≤ k) :
    (factorialBasis k j).eval (j : ℤ) = (k.factorial : ℤ) := by
  simpa only [factorialBasis, eval_mul, eval_C, eval_prod, eval_sub, eval_X] using
    signed_choose_mul_prod_sub_nodes hj

lemma eval_factorialBasis_of_ne {k i j : ℕ} (hi : i ≤ k) (hij : i ≠ j) :
    (factorialBasis k j).eval (i : ℤ) = 0 := by
  simp only [factorialBasis, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  have hz : (∏ a ∈ (range (k + 1)).erase j, ((i : ℤ) - a)) = 0 := by
    apply prod_eq_zero (mem_erase.mpr ⟨hij, mem_range.mpr (by omega)⟩)
    exact sub_self _
  rw [hz, mul_zero]

lemma natDegree_factorialBasis_le {k j : ℕ} (hj : j ≤ k) :
    (factorialBasis k j).natDegree ≤ k := by
  unfold factorialBasis
  calc
    _ ≤ (∏ i ∈ (range (k + 1)).erase j, (X - C (i : ℤ))).natDegree :=
      natDegree_C_mul_le _ _
    _ = k := by
      rw [natDegree_prod_of_monic _ _ (fun (i : ℕ) _ => monic_X_sub_C (i : ℤ))]
      simp only [natDegree_X_sub_C, sum_const, nsmul_eq_mul, mul_one,
        card_erase_of_mem (mem_range.mpr (by omega : j < k + 1)), card_range,
        Nat.add_sub_cancel]
      norm_cast

/-- Factorial-scaled Lagrange interpolation entirely in `ℤ[X]`. -/
theorem factorial_mul_eq_sum_factorialBasis (F : ℤ[X]) {k : ℕ}
    (hF : F.natDegree ≤ k) :
    C (k.factorial : ℤ) * F =
      ∑ j ∈ range (k + 1), C (F.eval (j : ℤ)) * factorialBasis k j := by
  have hbound {p : ℤ[X]} (hp : p.natDegree ≤ k) :
      p.degree < ((range (k + 1)).card : WithBot ℕ) := by
    calc
      _ ≤ (k : WithBot ℕ) := degree_le_of_natDegree_le hp
      _ < _ := by
        simp only [card_range, Nat.cast_withBot]
        exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self k)
  apply eq_of_degrees_lt_of_eval_index_eq (range (k + 1))
    (v := fun j : ℕ => (j : ℤ)) (Nat.cast_injective.injOn)
  · exact hbound ((natDegree_C_mul_le _ _).trans hF)
  · apply hbound
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_C_mul_le _ _).trans
      (natDegree_factorialBasis_le (by simpa only [mem_range, Nat.lt_succ_iff] using hj))
  · intro i hi
    have hik : i ≤ k := by simpa only [mem_range, Nat.lt_succ_iff] using hi
    rw [eval_mul, eval_C, eval_finsetSum, sum_eq_single i]
    · rw [eval_mul, eval_C, eval_factorialBasis_self hik, mul_comm]
    · intro j hj hji
      rw [eval_mul, eval_factorialBasis_of_ne hik hji.symm, mul_zero]
    · exact fun h => (h hi).elim

/-- If `d` divides the values at `0, ..., k`, it divides `k!` times every
coefficient. The assertion includes `k = 0` and the zero polynomial. -/
theorem dvd_factorial_mul_coeff (F : ℤ[X]) {k : ℕ} (hF : F.natDegree ≤ k)
    {d : ℤ} (hvalues : ∀ j : ℕ, j ≤ k → d ∣ F.eval (j : ℤ)) (i : ℕ) :
    d ∣ (k.factorial : ℤ) * F.coeff i := by
  have he := congrArg (fun p : ℤ[X] => p.coeff i)
    (factorial_mul_eq_sum_factorialBasis F hF)
  simp only [coeff_C_mul, finsetSum_coeff] at he
  rw [he]
  apply Finset.dvd_sum
  intro j hj
  exact dvd_mul_of_dvd_left (hvalues j (by simpa only [mem_range, Nat.lt_succ_iff] using hj)) _

/-- The linear coefficient after an affine substitution is the scaled derivative.
No nonzero-shift hypothesis is needed. -/
lemma coeff_one_comp_affine (f : ℤ[X]) (n h : ℤ) :
    (f.comp (C n + C h * X)).coeff 1 = h * f.derivative.eval n := by
  have he := coeff_zero_eq_eval_zero (f.comp (C n + C h * X)).derivative
  rw [coeff_derivative] at he
  simp only [Nat.cast_zero, zero_add, mul_one] at he
  rw [he]
  simp only [derivative_comp, derivative_add, derivative_C, derivative_C_mul_X,
    zero_add, eval_mul, eval_C, eval_comp, eval_add, eval_X, mul_zero, add_zero]

/-- Sharp factorial many-shift derivative constraint. It holds for all integers
`n`, `h`, `d`, including `h = 0` and `d = 0`, and for `k = 0`. -/
theorem dvd_factorial_mul_shift_derivative (f : ℤ[X]) {k : ℕ}
    (hdeg : f.natDegree ≤ k) (n h d : ℤ)
    (hvalues : ∀ j : ℕ, j ≤ k → d ∣ f.eval (n + (j : ℤ) * h)) :
    d ∣ (k.factorial : ℤ) * h * f.derivative.eval n := by
  have hlin : (C n + C h * X : ℤ[X]).natDegree ≤ 1 := by
    rw [natDegree_C_add]
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  have hcomp : (f.comp (C n + C h * X)).natDegree ≤ k := by
    calc
      _ ≤ f.natDegree * (C n + C h * X : ℤ[X]).natDegree := natDegree_comp_le
      _ ≤ f.natDegree * 1 := Nat.mul_le_mul_left _ hlin
      _ ≤ k := by simpa using hdeg
  have hd := dvd_factorial_mul_coeff (f.comp (C n + C h * X)) hcomp
    (d := d) (fun j hj => by
      simpa only [eval_comp, eval_add, eval_C, eval_mul, eval_X, mul_comm] using hvalues j hj) 1
  simpa only [coeff_one_comp_affine, mul_assoc] using hd

/-- The explicit degree-only multiplier is nonzero, also in degree zero. -/
theorem factorial_multiplier_ne_zero (k : ℕ) : (k.factorial : ℤ) ≠ 0 :=
  Nat.cast_ne_zero.mpr k.factorial_ne_zero

/-- Integral resultant Bézout converts the derivative constraint into a constraint
linear in the shift. The resultant is the signed integer resultant, with its
actual degrees. Positive degree is essential: the default resultant of two
constant polynomials is `1`. No separability hypothesis is needed for divisibility. -/
theorem dvd_factorial_resultant_mul_shift (f : ℤ[X]) (hf : 0 < f.natDegree)
    {k : ℕ} (hdeg : f.natDegree ≤ k) (n h d : ℤ)
    (hvalues : ∀ j : ℕ, j ≤ k → d ∣ f.eval (n + (j : ℤ) * h)) :
    d ∣ (k.factorial : ℤ) * f.resultant f.derivative * h := by
  have hzero : d ∣ f.eval n := by simpa using hvalues 0 (Nat.zero_le k)
  have hder := dvd_factorial_mul_shift_derivative f hdeg n h d hvalues
  obtain ⟨u, v, _, _, huv⟩ := exists_mul_add_mul_eq_C_resultant f f.derivative
    le_rfl le_rfl (Or.inl hf.ne')
  have heval := congrArg (Polynomial.eval n) huv
  simp only [eval_add, eval_mul, eval_C] at heval
  have hid : (k.factorial : ℤ) * f.resultant f.derivative * h =
      ((k.factorial : ℤ) * h * u.eval n) * f.eval n +
        v.eval n * ((k.factorial : ℤ) * h * f.derivative.eval n) := by
    rw [← heval]
    ring
  rw [hid]
  exact dvd_add (dvd_mul_of_dvd_right hzero _) (dvd_mul_of_dvd_right hder _)

/-- If the derivative resultant is nonzero, the coefficient of the shift in the
preceding bound is nonzero. -/
theorem factorial_resultant_ne_zero (f : ℤ[X]) (k : ℕ)
    (hr : f.resultant f.derivative ≠ 0) :
    (k.factorial : ℤ) * f.resultant f.derivative ≠ 0 :=
  mul_ne_zero (factorial_multiplier_ne_zero k) hr

/-! ## The exact cubic three-shift constraint -/

/-- At the bad prime `2`, a value of `X³ + 2` has valuation at most one. -/
lemma cubic_not_four_dvd (n : ℤ) : ¬ (4 : ℤ) ∣ n ^ 3 + 2 := by
  intro hd
  have he : (n : ZMod 4) ^ 3 + 2 = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 3 + 2) 4).mpr hd
  exact (show ∀ x : ZMod 4, x ^ 3 + 2 ≠ 0 by decide) (n : ZMod 4) he

/-- At the bad prime `3`, a value of `X³ + 2` has valuation at most one. -/
lemma cubic_not_nine_dvd (n : ℤ) : ¬ (9 : ℤ) ∣ n ^ 3 + 2 := by
  intro hd
  have he : (n : ZMod 9) ^ 3 + 2 = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 3 + 2) 9).mpr hd
  exact (show ∀ x : ZMod 9, x ^ 3 + 2 ≠ 0 by decide) (n : ZMod 9) he

lemma two_dvd_shift_of_cubic_roots (n h : ℤ)
    (h0 : (2 : ℤ) ∣ n ^ 3 + 2) (h1 : (2 : ℤ) ∣ (n + h) ^ 3 + 2) :
    (2 : ℤ) ∣ h := by
  have hp : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  have hn : (2 : ℤ) ∣ n := hp.dvd_of_dvd_pow (by simpa using dvd_sub h0 (dvd_refl 2))
  have hnh : (2 : ℤ) ∣ n + h :=
    hp.dvd_of_dvd_pow (by simpa using dvd_sub h1 (dvd_refl 2))
  simpa only [add_sub_cancel_left] using dvd_sub hnh hn

lemma three_dvd_shift_of_cubic_roots (n h : ℤ)
    (h0 : (3 : ℤ) ∣ n ^ 3 + 2) (h1 : (3 : ℤ) ∣ (n + h) ^ 3 + 2) :
    (3 : ℤ) ∣ h := by
  have he0 : (n : ZMod 3) ^ 3 + 2 = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 3 + 2) 3).mpr h0
  have he1 : ((n : ZMod 3) + (h : ZMod 3)) ^ 3 + 2 = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ((n + h) ^ 3 + 2) 3).mpr h1
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd h 3).mp
  exact (show ∀ x y : ZMod 3, x ^ 3 + 2 = 0 → (x + y) ^ 3 + 2 = 0 → y = 0
    by decide) (n : ZMod 3) (h : ZMod 3) he0 he1

/-- Three equally spaced roots of `X³ + 2` modulo a prime power force the
shift to be divisible by that prime power, including the bad primes `2` and `3`. -/
theorem prime_pow_dvd_shift_of_cubic_roots {p k : ℕ} (hp : p.Prime) (n h : ℤ)
    (h0 : (p : ℤ) ^ k ∣ n ^ 3 + 2)
    (h1 : (p : ℤ) ^ k ∣ (n + h) ^ 3 + 2)
    (h2 : (p : ℤ) ^ k ∣ (n + 2 * h) ^ 3 + 2) :
    (p : ℤ) ^ k ∣ h := by
  by_cases hk0 : k = 0
  · simp [hk0]
  have hp0 : (p : ℤ) ∣ n ^ 3 + 2 := (dvd_pow_self _ hk0).trans h0
  have hp1 : (p : ℤ) ∣ (n + h) ^ 3 + 2 := (dvd_pow_self _ hk0).trans h1
  have hp2 : (p : ℤ) ∣ (n + 2 * h) ^ 3 + 2 := (dvd_pow_self _ hk0).trans h2
  by_cases he2 : p = 2
  · subst p
    have hk : k ≤ 1 := by
      by_contra hk
      have hsq := (pow_dvd_pow (2 : ℤ) (show 2 ≤ k by omega)).trans h0
      exact cubic_not_four_dvd n (by norm_num at hsq ⊢; exact hsq)
    exact (pow_dvd_pow (2 : ℤ) hk).trans
      (by simpa only [pow_one] using two_dvd_shift_of_cubic_roots n h hp0 hp1)
  by_cases he3 : p = 3
  · subst p
    have hk : k ≤ 1 := by
      by_contra hk
      have hsq := (pow_dvd_pow (3 : ℤ) (show 2 ≤ k by omega)).trans h0
      exact cubic_not_nine_dvd n (by norm_num at hsq ⊢; exact hsq)
    exact (pow_dvd_pow (3 : ℤ) hk).trans
      (by simpa only [pow_one] using three_dvd_shift_of_cubic_roots n h hp0 hp1)
  have hpI : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hn2 : ¬ (p : ℤ) ∣ 2 := by
    intro hd
    apply he2
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast hd)
  have hn3 : ¬ (p : ℤ) ∣ 3 := by
    intro hd
    apply he3
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (by exact_mod_cast hd)
  have hn6 : ¬ (p : ℤ) ∣ 6 := by
    intro hd
    have hd' : (p : ℤ) ∣ 2 * 3 := by simpa using hd
    exact (hpI.dvd_or_dvd hd').elim hn2 hn3
  have hsecond : (p : ℤ) ∣ 6 * h ^ 2 * (n + h) := by
    convert! dvd_add (dvd_sub hp2 (dvd_mul_of_dvd_right hp1 2)) hp0 using 1
    ring
  have hph : (p : ℤ) ∣ h := by
    by_contra hh
    have hn6h : ¬ (p : ℤ) ∣ 6 * h ^ 2 := by
      intro hd
      exact (hpI.dvd_or_dvd hd).elim hn6 (fun hd => hh (hpI.dvd_of_dvd_pow hd))
    have hnh : (p : ℤ) ∣ n + h := (hpI.dvd_or_dvd hsecond).resolve_left hn6h
    apply hn2
    simpa only [add_sub_cancel_left] using dvd_sub hp1 (dvd_pow hnh (by decide : 3 ≠ 0))
  have hpn : ¬ (p : ℤ) ∣ n := by
    intro hn
    apply hn2
    simpa only [add_sub_cancel_left] using dvd_sub hp0 (dvd_pow hn (by decide : 3 ≠ 0))
  have hbracket : ¬ (p : ℤ) ∣ 3 * n ^ 2 + 3 * n * h + h ^ 2 := by
    intro hb
    have ht : (p : ℤ) ∣ 3 * n * h + h ^ 2 :=
      dvd_add (dvd_mul_of_dvd_right hph _) (dvd_pow hph (by decide : 2 ≠ 0))
    have hb' : (p : ℤ) ∣ 3 * n ^ 2 := by
      convert! dvd_sub hb ht using 1
      ring
    exact (hpI.dvd_or_dvd hb').elim hn3 (fun hd => hpn (hpI.dvd_of_dvd_pow hd))
  apply hpI.pow_dvd_of_dvd_mul_right k hbracket
  convert! dvd_sub h1 h0 using 1
  ring

/-- The exact cubic common-root implication over **every** integer modulus.
No positivity or nonzero hypotheses on the modulus or shift are necessary. -/
theorem dvd_shift_of_cubic_roots (n h d : ℤ)
    (h0 : d ∣ n ^ 3 + 2) (h1 : d ∣ (n + h) ^ 3 + 2)
    (h2 : d ∣ (n + 2 * h) ^ 3 + 2) : d ∣ h := by
  apply Int.natAbs_dvd_natAbs.mp
  apply (Nat.dvd_iff_prime_pow_dvd_dvd h.natAbs d.natAbs).mpr
  intro p k hp hpk
  have hpd : (p : ℤ) ^ k ∣ d := by
    rw [← Nat.cast_pow, Int.natCast_dvd]
    exact hpk
  have hd := prime_pow_dvd_shift_of_cubic_roots hp n h
    (hpd.trans h0) (hpd.trans h1) (hpd.trans h2)
  simpa only [← Nat.cast_pow, Int.natCast_dvd] using hd

/-- The elementary converse, in a form also usable for further shifts. -/
lemma cubic_dvd_add_of_dvd_shift (n h d : ℤ) (h0 : d ∣ n ^ 3 + 2) (hh : d ∣ h) :
    d ∣ (n + h) ^ 3 + 2 := by
  convert! dvd_add h0 (dvd_mul_of_dvd_left hh (3 * n ^ 2 + 3 * n * h + h ^ 2)) using 1
  ring

/-- Exact three-shift divisibility equivalence for `X³ + 2`. -/
theorem cubic_three_shift_dvd_iff (n h d : ℤ) :
    (d ∣ n ^ 3 + 2 ∧ d ∣ (n + h) ^ 3 + 2 ∧ d ∣ (n + 2 * h) ^ 3 + 2) ↔
      (d ∣ n ^ 3 + 2 ∧ d ∣ h) := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, dvd_shift_of_cubic_roots n h d h0 h1 h2⟩
  · rintro ⟨h0, hh⟩
    exact ⟨h0, cubic_dvd_add_of_dvd_shift n h d h0 hh,
      cubic_dvd_add_of_dvd_shift n (2 * h) d h0 (dvd_mul_of_dvd_right hh 2)⟩

/-- The exact gcd identity, with all gcds nonnegative via `Int.natAbs`.
In particular it is valid for negative inputs and for the zero shift. -/
theorem cubic_three_shift_gcd (n h : ℤ) :
    Nat.gcd (n ^ 3 + 2).natAbs
      (Nat.gcd ((n + h) ^ 3 + 2).natAbs ((n + 2 * h) ^ 3 + 2).natAbs) =
      Nat.gcd (n ^ 3 + 2).natAbs h.natAbs := by
  have hd (a : ℕ) :
      a ∣ Nat.gcd (n ^ 3 + 2).natAbs
        (Nat.gcd ((n + h) ^ 3 + 2).natAbs ((n + 2 * h) ^ 3 + 2).natAbs) ↔
      a ∣ Nat.gcd (n ^ 3 + 2).natAbs h.natAbs := by
    simp only [Nat.dvd_gcd_iff]
    simpa only [Int.natCast_dvd] using cubic_three_shift_dvd_iff n h (a : ℤ)
  exact Nat.dvd_antisymm ((hd _).mp dvd_rfl) ((hd _).mpr dvd_rfl)

end Erdos975.ManyShiftDivisibility
