import Submission.Erdos975NonmonicNormalization
import Mathlib

/-!
Finite ingredients for an unrestricted power-base split.  This file proves
no analytic root estimate, determinant bound, event asymptotic, or instance
of Erdős 975, and it imports no admitted specification theorem.
-/

open Polynomial Finset

namespace Erdos975SquarefreeScale975

/-- A positive base is a squarefree factor times a square.  These factors
are not asserted to be coprime. -/
theorem squarefree_square_factorization (b : ℕ) (hb : 0 < b) :
    ∃ a r : ℕ, 0 < a ∧ 0 < r ∧ Squarefree a ∧ b = a * r ^ 2 := by
  obtain ⟨a, r, ha, hr, hab, hsq⟩ := Nat.sq_mul_squarefree_of_pos hb
  exact ⟨a, r, ha, hr, hsq, by simpa only [mul_comm] using hab.symm⟩

/-- Both factors give power divisors, even if the factors share primes. -/
theorem two_power_divisors (a r k m : ℕ) (h : (a * r ^ 2) ^ k ∣ m) :
    a ^ k ∣ m ∧ r ^ (2 * k) ∣ m := by
  have h' : a ^ k * r ^ (2 * k) ∣ m := by
    simpa only [mul_pow, pow_mul] using h
  constructor
  · exact dvd_trans (dvd_mul_right (a ^ k) (r ^ (2 * k))) h'
  · exact dvd_trans (dvd_mul_left (r ^ (2 * k)) (a ^ k)) h'

/-- The finite event split used with a large original base.  The last
inequality keeps the exact squarefree base when the square factor is small. -/
theorem squarefree_or_large_square_base (b k m R : ℕ) (hb : 0 < b)
    (h : b ^ k ∣ m) :
    ∃ a r : ℕ, 0 < a ∧ 0 < r ∧ Squarefree a ∧ b = a * r ^ 2 ∧
      a ^ k ∣ m ∧ r ^ (2 * k) ∣ m ∧ (R < r ∨ b ≤ a * R ^ 2) := by
  obtain ⟨a, r, ha, hr, hsq, heq⟩ := squarefree_square_factorization b hb
  have hp : (a * r ^ 2) ^ k ∣ m := by simpa only [← heq] using h
  obtain ⟨ha_div, hr_div⟩ := two_power_divisors a r k m hp
  refine ⟨a, r, ha, hr, hsq, heq, ha_div, hr_div, ?_⟩
  by_cases hR : R < r
  · exact Or.inl hR
  · right
    have hrR : r ≤ R := by omega
    rw [heq]
    exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left hrR 2)

/-- Integral coefficient formula for `a^(d-1) f(T/a)` when `f` has
leading coefficient `a` and degree `d`.  No division in `ℤ` is used. -/
noncomputable def monicScale (f : ℤ[X]) (a : ℤ) (d : ℕ) : ℤ[X] :=
  X ^ d + ∑ i ∈ range d, C (f.coeff i * a ^ (d - 1 - i)) * X ^ i

/-- The displayed integer polynomial is monic, independently of `a`. -/
theorem monicScale_monic (f : ℤ[X]) (a : ℤ) (d : ℕ) :
    (monicScale f a d).Monic := by
  unfold monicScale
  apply Polynomial.monic_X_pow_add
  apply lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
  apply (Finset.sup_lt_iff (by simp)).mpr
  intro i hi
  rw [Polynomial.C_mul_X_pow_eq_monomial]
  exact lt_of_le_of_lt (Polynomial.degree_monomial_le _ _) (by
    exact_mod_cast Finset.mem_range.mp hi)

/-- The exact evaluation identity for the integral monic transform. -/
theorem monicScale_eval (f : ℤ[X]) (a n : ℤ) (d : ℕ)
    (hd : 1 ≤ d) (hdeg : f.natDegree ≤ d) (hlead : f.coeff d = a) :
    (monicScale f a d).eval (a * n) = a ^ (d - 1) * f.eval n := by
  have hnat : f.natDegree < d + 1 := by omega
  have heval : f.eval n = (∑ i ∈ range d, f.coeff i * n ^ i) + a * n ^ d := by
    rw [Polynomial.eval_eq_sum_range' hnat n, Finset.sum_range_succ, hlead]
  have hsum :
      (∑ i ∈ range d, (f.coeff i * a ^ (d - 1 - i)) * (a * n) ^ i) =
        a ^ (d - 1) * (∑ i ∈ range d, f.coeff i * n ^ i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hii : i ≤ d - 1 := by
      have := Finset.mem_range.mp hi
      omega
    have hpow : a ^ (d - 1 - i) * a ^ i = a ^ (d - 1) := by
      rw [← pow_add, Nat.sub_add_cancel hii]
    rw [mul_pow]
    calc
      f.coeff i * a ^ (d - 1 - i) * (a ^ i * n ^ i) =
          (a ^ (d - 1 - i) * a ^ i) * (f.coeff i * n ^ i) := by ring
      _ = a ^ (d - 1) * (f.coeff i * n ^ i) := by rw [hpow]
  have hpow : a ^ (d - 1) * a = a ^ d := by
    rw [← pow_succ]
    congr 1
    omega
  rw [heval]
  simp only [monicScale, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
  rw [hsum, mul_pow]
  rw [← hpow]
  ring

/-- Divisibility transfers through the exact monic-scale evaluation; the
scaling coefficient need not be coprime to the divisor. -/
theorem monicScale_transfers_divisibility (f : ℤ[X]) (a n : ℤ) (d : ℕ)
    (hd : 1 ≤ d) (hdeg : f.natDegree ≤ d) (hlead : f.coeff d = a)
    (u : ℤ) (h : u ∣ f.eval n) : u ∣ (monicScale f a d).eval (a * n) := by
  rw [monicScale_eval f a n d hd hdeg hlead]
  exact dvd_mul_of_dvd_right h _

/-- For the actual degree and leading coefficient, the explicit coefficient
formula agrees with Mathlib's integral normalization. -/
theorem monicScale_eq_integralNormalization (f : ℤ[X])
    (hf : f ≠ 0) (hfdeg : f.natDegree ≠ 0) :
    monicScale f f.leadingCoeff f.natDegree = f.integralNormalization := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hcoeff : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have hinf : (Set.range (fun n : ℤ => f.leadingCoeff * n)).Infinite :=
    Set.infinite_range_of_injective (fun _ _ h => mul_left_cancel₀ hcoeff h)
  apply Set.Infinite.mono ?_ hinf
  rintro _ ⟨n, rfl⟩
  have hi := monicScale_eval f f.leadingCoeff n f.natDegree
    (Nat.one_le_iff_ne_zero.mpr hfdeg) le_rfl Polynomial.coeff_natDegree
  have hn := Erdos975NonmonicNormalization.normalization_eval_mul f hfdeg ℤ
    (RingHom.id ℤ) n
  simp only [RingHom.id_apply, Polynomial.map_id] at hn
  exact hi.trans hn.symm

/-- Irreducibility of the transformed polynomial holds for every nonconstant
irreducible integer polynomial, including nonmonic ones. -/
theorem monicScale_irreducible (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) :
    Irreducible (monicScale f f.leadingCoeff f.natDegree) := by
  rw [monicScale_eq_integralNormalization f hirr.ne_zero hfdeg]
  exact Erdos975NonmonicNormalization.normalization_irreducible f hfdeg hirr

end Erdos975SquarefreeScale975

#print axioms Erdos975SquarefreeScale975.squarefree_square_factorization
#print axioms Erdos975SquarefreeScale975.two_power_divisors
#print axioms Erdos975SquarefreeScale975.squarefree_or_large_square_base
#print axioms Erdos975SquarefreeScale975.monicScale_monic
#print axioms Erdos975SquarefreeScale975.monicScale_eval
#print axioms Erdos975SquarefreeScale975.monicScale_transfers_divisibility
#print axioms Erdos975SquarefreeScale975.monicScale_eq_integralNormalization
#print axioms Erdos975SquarefreeScale975.monicScale_irreducible
