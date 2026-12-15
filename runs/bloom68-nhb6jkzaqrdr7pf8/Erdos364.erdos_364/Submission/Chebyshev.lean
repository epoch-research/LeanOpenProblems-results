import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Odd Chebyshev Polynomial Factorizations and Divisibility

For any odd index `k = 2 * r + 1`, the Chebyshev polynomial of the first kind `T_k(X)` satisfies:
* `T_{2r+1}(X) = X * Phi_r(X)` with `Phi_r(0) = (-1)^r * (2r + 1)`
* `T_{2r+1}(X) - 1 = (X - 1) * M_r(X)^2` with `M_r(X) = U_r(X) + U_{r-1}(X)` and `M_r(1) = 2r + 1`
* `T_{2r+1}(X) + 1 = (X + 1) * P_r(X)^2` with `P_r(X) = U_r(X) - U_{r-1}(X)` and
  `P_r(-1) = (-1)^r * (2r + 1)`

Consequently, for any `u : ℤ`:
* Any common divisor of `u` and `Phi_r(u)` divides `2r + 1`.
* Any common divisor of `u - 1` and `M_r(u)` divides `2r + 1`.
* Any common divisor of `u + 1` and `P_r(u)` divides `2r + 1`.
-/

namespace Erdos364

open Polynomial Polynomial.Chebyshev

/-- The quotient polynomial `Phi R r` such that `X * Phi R r = T R (2 * r + 1)`. -/
noncomputable def Phi (R : Type*) [CommRing R] : ℕ → R[X]
  | 0 => 1
  | r + 1 => 2 * T R (2 * (r + 1 : ℤ)) - Phi R r

/-- The polynomial `M R r = U R r + U R (r - 1)` such that
`T R (2 * r + 1) - 1 = (X - 1) * (M R r) ^ 2`. -/
noncomputable def M (R : Type*) [CommRing R] (r : ℤ) : R[X] := U R r + U R (r - 1)

/-- The polynomial `P R r = U R r - U R (r - 1)` such that
`T R (2 * r + 1) + 1 = (X + 1) * (P R r) ^ 2`. -/
noncomputable def P (R : Type*) [CommRing R] (r : ℤ) : R[X] := U R r - U R (r - 1)

theorem X_mul_Phi (R : Type*) [CommRing R] (r : ℕ) :
    X * Phi R r = T R (2 * (r : ℤ) + 1) := by
  induction r with
  | zero => simp [Phi]
  | succ r ih =>
    simp only [Phi, mul_sub, ih]
    have h := T_add_two R (2 * (r : ℤ) + 1)
    rw [show 2 * (r : ℤ) + 1 + 2 = 2 * ((r + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
        show 2 * (r : ℤ) + 1 + 1 = 2 * ((r : ℤ) + 1) by ring] at h
    linear_combination -h

theorem Phi_eval_zero (R : Type*) [CommRing R] (r : ℕ) :
    (Phi R r).eval 0 = (r : ℤ).negOnePow * (2 * (r : ℤ) + 1) := by
  induction r with
  | zero => simp [Phi]
  | succ r ih =>
    simp only [Phi, eval_sub, eval_mul, eval_ofNat, T_eval_two_mul_zero, ih]
    push_cast
    rw [Int.negOnePow_add, Int.negOnePow_one]
    push_cast
    ring

theorem X_sub_one_mul_M (R : Type*) [CommRing R] (r : ℤ) :
    (X - 1) * M R r = T R (r + 1) - T R r := by
  dsimp [M]
  have h1 := T_eq_X_mul_U_sub_U R (r - 1)
  have h2 := T_eq_U_sub_X_mul_U R r
  rw [show r - 1 + 2 = r + 1 by ring, show r - 1 + 1 = r by ring] at h1
  linear_combination -h1 + h2

theorem X_add_one_mul_P (R : Type*) [CommRing R] (r : ℤ) :
    (X + 1) * P R r = T R (r + 1) + T R r := by
  dsimp [P]
  have h1 := T_eq_X_mul_U_sub_U R (r - 1)
  have h2 := T_eq_U_sub_X_mul_U R r
  rw [show r - 1 + 2 = r + 1 by ring, show r - 1 + 1 = r by ring] at h1
  linear_combination -h1 - h2

theorem two_mul_X_sub_one_mul_T_odd_sub_one (R : Type*) [CommRing R] (r : ℤ) :
    2 * (X - 1) * (T R (2 * r + 1) - 1) = 2 * (X - 1) * ((X - 1) * M R r ^ 2) := by
  have hM := X_sub_one_mul_M R r
  have h1 := T_mul_T R (r + 1) (r + 1)
  have h2 := T_mul_T R r r
  have h3 := T_mul_T R (r + 1) r
  have h4 := T_add_two R (2 * r)
  rw [show r + 1 + (r + 1) = 2 * r + 2 by ring, show r + 1 - (r + 1) = 0 by ring, T_zero] at h1
  rw [show r + r = 2 * r by ring, sub_self, T_zero] at h2
  rw [show r + 1 + r = 2 * r + 1 by ring, show r + 1 - r = 1 by ring, T_one] at h3
  linear_combination -h1 - h2 + 2 * h3 - h4 - (2 * T R (r + 1) - 2 * T R r + 2 * (X - 1) * M R r) * hM

theorem two_mul_X_add_one_mul_T_odd_add_one (R : Type*) [CommRing R] (r : ℤ) :
    2 * (X + 1) * (T R (2 * r + 1) + 1) = 2 * (X + 1) * ((X + 1) * P R r ^ 2) := by
  have hP := X_add_one_mul_P R r
  have h1 := T_mul_T R (r + 1) (r + 1)
  have h2 := T_mul_T R r r
  have h3 := T_mul_T R (r + 1) r
  have h4 := T_add_two R (2 * r)
  rw [show r + 1 + (r + 1) = 2 * r + 2 by ring, show r + 1 - (r + 1) = 0 by ring, T_zero] at h1
  rw [show r + r = 2 * r by ring, sub_self, T_zero] at h2
  rw [show r + 1 + r = 2 * r + 1 by ring, show r + 1 - r = 1 by ring, T_one] at h3
  linear_combination -h1 - h2 - 2 * h3 - h4 - (2 * T R (r + 1) + 2 * T R r + 2 * (X + 1) * P R r) * hP

theorem T_odd_sub_one_int (r : ℤ) :
    T ℤ (2 * r + 1) - 1 = (X - 1) * M ℤ r ^ 2 := by
  have hne : (2 * (X - 1) : ℤ[X]) ≠ 0 := by
    intro h
    have := congr_arg (fun p : ℤ[X] => p.eval 0) h
    simp at this
  exact mul_left_cancel₀ hne (two_mul_X_sub_one_mul_T_odd_sub_one ℤ r)

theorem T_odd_add_one_int (r : ℤ) :
    T ℤ (2 * r + 1) + 1 = (X + 1) * P ℤ r ^ 2 := by
  have hne : (2 * (X + 1) : ℤ[X]) ≠ 0 := by
    intro h
    have := congr_arg (fun p : ℤ[X] => p.eval 0) h
    simp at this
  exact mul_left_cancel₀ hne (two_mul_X_add_one_mul_T_odd_add_one ℤ r)

theorem M_eval_one (R : Type*) [CommRing R] (r : ℤ) :
    (M R r).eval 1 = 2 * r + 1 := by
  simp [M, U_eval_one]
  ring

theorem P_eval_neg_one (R : Type*) [CommRing R] (r : ℤ) :
    (P R r).eval (-1) = r.negOnePow * (2 * r + 1) := by
  simp only [P, eval_sub, U_eval_neg_one, Int.negOnePow_sub, Int.negOnePow_one]
  push_cast
  ring

theorem T_odd_eval_eq_mul_Phi_eval (r : ℕ) (u : ℤ) :
    (T ℤ (2 * (r : ℤ) + 1)).eval u = u * (Phi ℤ r).eval u := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u) (X_mul_Phi ℤ r)
  simpa using h.symm

theorem T_odd_eval_sub_one (r u : ℤ) :
    (T ℤ (2 * r + 1)).eval u - 1 = (u - 1) * ((M ℤ r).eval u) ^ 2 := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u) (T_odd_sub_one_int r)
  simpa using h

theorem T_odd_eval_add_one (r u : ℤ) :
    (T ℤ (2 * r + 1)).eval u + 1 = (u + 1) * ((P ℤ r).eval u) ^ 2 := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u) (T_odd_add_one_int r)
  simpa using h

theorem U_cassini_int (r : ℤ) :
    U ℤ r ^ 2 - 2 * X * U ℤ r * U ℤ (r - 1) + U ℤ (r - 1) ^ 2 = 1 := by
  have h1 := T_odd_sub_one_int r
  have h2 := T_odd_add_one_int r
  dsimp [M, P] at h1 h2
  apply mul_left_cancel₀ (two_ne_zero (α := ℤ[X]))
  linear_combination h1 - h2

theorem T_odd_sub_X_int (r : ℤ) :
    T ℤ (2 * r + 1) - X = 2 * (X ^ 2 - 1) * U ℤ r * U ℤ (r - 1) := by
  have h1 := T_odd_sub_one_int r
  have h2 := T_odd_add_one_int r
  dsimp [M, P] at h1 h2
  apply mul_left_cancel₀ (two_ne_zero (α := ℤ[X]))
  linear_combination (X + 1) * h1 - (X - 1) * h2

theorem T_odd_eval_sub_self (r u : ℤ) :
    (T ℤ (2 * r + 1)).eval u - u = 2 * (u ^ 2 - 1) * (U ℤ r).eval u * (U ℤ (r - 1)).eval u := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u) (T_odd_sub_X_int r)
  simpa using h

theorem sq_sub_one_dvd_Phi_eval_sub_one (r : ℕ) (u : ℤ) :
    u ^ 2 - 1 ∣ (Phi ℤ r).eval u - 1 := by
  have h1 := T_odd_eval_sub_self r u
  rw [T_odd_eval_eq_mul_Phi_eval] at h1
  have hdvd : u ^ 2 - 1 ∣ u * ((Phi ℤ r).eval u - 1) := by
    refine ⟨2 * (U ℤ r).eval u * (U ℤ (r - 1)).eval u, ?_⟩
    linear_combination h1
  have hcop : IsCoprime (u ^ 2 - 1) u := ⟨-1, u, by ring⟩
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- The polynomial Pell identity `T_m(X)^2 - (X^2 - 1) * U_{m-1}(X)^2 = 1`. -/
theorem T_sq_sub_mul_U_sq_int (m : ℤ) :
    T ℤ m ^ 2 - (X ^ 2 - 1) * U ℤ (m - 1) ^ 2 = 1 := by
  have h1 := U_cassini_int m
  have h2 := U_eq_X_mul_U_add_T ℤ (m - 1)
  rw [show m - 1 + 1 = m by ring] at h2
  linear_combination h1 - (U ℤ m - X * U ℤ (m - 1) + T ℤ m) * h2

theorem T_even_sub_one_int (m : ℤ) :
    T ℤ (2 * m) - 1 = 2 * (X ^ 2 - 1) * U ℤ (m - 1) ^ 2 := by
  have h1 := T_mul_T ℤ m m
  have h2 := T_sq_sub_mul_U_sq_int m
  rw [show m + m = 2 * m by ring, sub_self, T_zero] at h1
  linear_combination -h1 + 2 * h2

theorem Phi_succ_add_Phi_int (r : ℕ) :
    Phi ℤ (r + 1) + Phi ℤ r = 2 + 4 * (X ^ 2 - 1) * U ℤ r ^ 2 := by
  simp only [Phi]
  have h1 := T_even_sub_one_int (r + 1 : ℤ)
  rw [show (r + 1 : ℤ) - 1 = (r : ℤ) by ring] at h1
  linear_combination 2 * h1

theorem four_mul_sq_sub_one_dvd_Phi_eval_sub_one (r : ℕ) (u : ℤ) :
    4 * (u ^ 2 - 1) ∣ (Phi ℤ r).eval u - 1 := by
  induction r with
  | zero => simp [Phi]
  | succ r ih =>
    have h1 := congr_arg (fun p : ℤ[X] => p.eval u) (Phi_succ_add_Phi_int r)
    simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_ofNat] at h1
    have h2 : (Phi ℤ (r + 1)).eval u - 1 =
        4 * (u ^ 2 - 1) * ((U ℤ r).eval u) ^ 2 - ((Phi ℤ r).eval u - 1) := by
      linear_combination h1
    rw [h2]
    exact dvd_sub (dvd_mul_right _ _) ih

theorem four_mul_sq_dvd_Phi_eval_sub (r : ℕ) (u : ℤ) :
    4 * u ^ 2 ∣ (Phi ℤ r).eval u - (r : ℤ).negOnePow * (2 * (r : ℤ) + 1) := by
  induction r with
  | zero => simp [Phi]
  | succ r ih =>
    simp only [Phi, eval_sub, eval_mul, eval_ofNat]
    have hu : (T ℤ (2 * (r + 1 : ℤ))).eval u = (T ℤ (r + 1 : ℤ)).eval (2 * u ^ 2 - 1) := by
      have hmul := T_mul ℤ (r + 1 : ℤ) 2
      rw [mul_comm (r + 1 : ℤ) 2] at hmul
      have h := congr_arg (fun p : ℤ[X] => p.eval u) hmul
      simpa [T_two] using h
    have hdvd_T : 2 * u ^ 2 ∣ (T ℤ (2 * (r + 1 : ℤ))).eval u - (r + 1 : ℤ).negOnePow := by
      have hsub := sub_dvd_eval_sub (2 * u ^ 2 - 1) (-1) (T ℤ (r + 1 : ℤ))
      rw [show 2 * u ^ 2 - 1 - (-1) = 2 * u ^ 2 by ring, T_eval_neg_one, ← hu] at hsub
      exact hsub
    rcases hdvd_T with ⟨k, hk⟩
    rcases ih with ⟨m, hm⟩
    refine ⟨k - m, ?_⟩
    push_cast at hk ⊢
    rw [Int.negOnePow_add, Int.negOnePow_one] at hk ⊢
    push_cast at hk ⊢
    linear_combination 2 * hk - hm

theorem T_mul_eval (m n u : ℤ) :
    (T ℤ (m * n)).eval u = (T ℤ m).eval ((T ℤ n).eval u) := by
  rw [T_mul, eval_comp]

theorem dvd_two_mul_add_one_of_dvd_Phi_eval {r : ℕ} {u d : ℤ}
    (hdu : d ∣ u) (hdPhi : d ∣ (Phi ℤ r).eval u) :
    d ∣ 2 * (r : ℤ) + 1 := by
  have hsub : u - 0 ∣ (Phi ℤ r).eval u - (Phi ℤ r).eval 0 := sub_dvd_eval_sub u 0 (Phi ℤ r)
  rw [sub_zero, Phi_eval_zero] at hsub
  have hd_sub : d ∣ (Phi ℤ r).eval u - (r : ℤ).negOnePow * (2 * (r : ℤ) + 1) := dvd_trans hdu hsub
  have hd_term : d ∣ (r : ℤ).negOnePow * (2 * (r : ℤ) + 1) := (dvd_sub_right hdPhi).mp hd_sub
  exact (IsUnit.dvd_mul_left (Units.isUnit _)).mp hd_term

theorem dvd_two_mul_add_one_of_dvd_M_eval {r u d : ℤ}
    (hdu : d ∣ u - 1) (hdM : d ∣ (M ℤ r).eval u) :
    d ∣ 2 * r + 1 := by
  have hsub : u - 1 ∣ (M ℤ r).eval u - (M ℤ r).eval 1 := sub_dvd_eval_sub u 1 (M ℤ r)
  rw [M_eval_one] at hsub
  have hd_sub : d ∣ (M ℤ r).eval u - (2 * r + 1) := dvd_trans hdu hsub
  exact (dvd_sub_right hdM).mp hd_sub

theorem dvd_two_mul_add_one_of_dvd_P_eval {r u d : ℤ}
    (hdu : d ∣ u + 1) (hdP : d ∣ (P ℤ r).eval u) :
    d ∣ 2 * r + 1 := by
  have hsub : u - (-1) ∣ (P ℤ r).eval u - (P ℤ r).eval (-1) := sub_dvd_eval_sub u (-1) (P ℤ r)
  rw [sub_neg_eq_add, P_eval_neg_one] at hsub
  have hd_sub : d ∣ (P ℤ r).eval u - r.negOnePow * (2 * r + 1) := dvd_trans hdu hsub
  have hd_term : d ∣ r.negOnePow * (2 * r + 1) := (dvd_sub_right hdP).mp hd_sub
  exact (IsUnit.dvd_mul_left (Units.isUnit _)).mp hd_term

/-- Auxiliary polynomial sequence for proving `C_p(x) = x^p` in characteristic `p`. -/
noncomputable def H (R : Type*) [CommRing R] (x : R) : ℕ → R[X]
  | 0 => 0
  | 1 => 0
  | n + 2 => Polynomial.C x * H R x (n + 1) - H R x n + (X ^ n + (Polynomial.C x - X) ^ n)

theorem pow_add_sub_pow_eq_C_eval_add_mul_H (R : Type*) [CommRing R] (x : R) (n : ℕ) :
    (X : R[X]) ^ n + (Polynomial.C x - X) ^ n =
      Polynomial.C ((Polynomial.Chebyshev.C R n).eval x) +
        (X ^ 2 - Polynomial.C x * X + 1) * H R x n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, C_zero, eval_ofNat, map_ofNat, H, mul_zero, add_zero]
    exact one_add_one_eq_two
  | one => simp [H]
  | more n ih0 ih1 =>
    simp only [H]
    push_cast at ih0 ih1 ⊢
    rw [C_add_two, eval_sub, eval_mul, eval_X, map_sub, map_mul,
        pow_add X n 2, pow_add (Polynomial.C x - X) n 2]
    rw [pow_add X n 1, pow_add (Polynomial.C x - X) n 1] at ih1
    linear_combination Polynomial.C x * ih1 - ih0

theorem eq_zero_of_quad_mul_eq_C {R : Type*} [CommRing R] (x c : R) (Q : R[X])
    (h : (X ^ 2 - Polynomial.C x * X + 1) * Q = Polynomial.C c) : c = 0 := by
  have hQ : Q = 0 := by
    by_contra hne
    have hcoeff := congr_arg (fun p : R[X] => p.coeff (Q.natDegree + 2)) h
    rw [coeff_C_of_ne_zero (by omega)] at hcoeff
    have h1 : ((X ^ 2 - Polynomial.C x * X + 1) * Q).coeff (Q.natDegree + 2) = Q.leadingCoeff := by
      have hrew : (X ^ 2 - Polynomial.C x * X + 1) * Q =
          Q * X ^ 2 - Polynomial.C x * (Q * X) + Q := by ring
      have hlt1 : Q.natDegree < Q.natDegree + 1 := by omega
      have hlt2 : Q.natDegree < Q.natDegree + 2 := by omega
      rw [hrew, coeff_add, coeff_sub, coeff_mul_X_pow, coeff_C_mul, coeff_mul_X,
          coeff_eq_zero_of_natDegree_lt hlt1, coeff_eq_zero_of_natDegree_lt hlt2,
          mul_zero, sub_zero, add_zero, leadingCoeff]
    rw [h1, leadingCoeff_eq_zero] at hcoeff
    exact hne hcoeff
  rw [hQ, mul_zero] at h
  simpa using (congr_arg (fun p : R[X] => p.coeff 0) h).symm

theorem C_eval_zmod_prime (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    (Polynomial.Chebyshev.C (ZMod p) p).eval x = x := by
  have h1 := pow_add_sub_pow_eq_C_eval_add_mul_H (ZMod p) x p
  have h2 : (X : (ZMod p)[X]) ^ p + (Polynomial.C x - X) ^ p = Polynomial.C x := by
    rw [← add_pow_char, add_sub_cancel, ← map_pow, ZMod.pow_card]
  rw [h2] at h1
  have h3 : (X ^ 2 - Polynomial.C x * X + 1) * H (ZMod p) x p =
      Polynomial.C (x - (Polynomial.Chebyshev.C (ZMod p) p).eval x) := by
    rw [map_sub]
    linear_combination -h1
  have h4 := eq_zero_of_quad_mul_eq_C x _ _ h3
  exact (sub_eq_zero.mp h4).symm

theorem two_mul_T_eval_zmod_prime (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    2 * (T (ZMod p) p).eval x = 2 * x := by
  have h1 := congr_arg (fun q : (ZMod p)[X] => q.eval x) (C_comp_two_mul_X (ZMod p) p)
  simp only [eval_comp, eval_mul, eval_ofNat, eval_X, C_eval_zmod_prime] at h1
  exact h1.symm

theorem prime_dvd_two_mul_T_eval_sub (p : ℕ) (hp : p.Prime) (u : ℤ) :
    (p : ℤ) ∣ 2 * ((T ℤ p).eval u - u) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have hmap := algebraMap_eval_T (R := ℤ) (R' := ZMod p) u p
  simp only [eq_intCast] at hmap
  rw [hmap, mul_sub, two_mul_T_eval_zmod_prime, sub_self]

theorem odd_prime_dvd_T_eval_sub {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (u : ℤ) :
    (p : ℤ) ∣ (T ℤ p).eval u - u := by
  have hdvd := prime_dvd_two_mul_T_eval_sub p hp u
  have hcop : IsCoprime (p : ℤ) ((2 : ℕ) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    exact (hp.coprime_iff_not_dvd).mpr
      (fun h => hodd (le_antisymm (Nat.le_of_dvd (by decide) h) hp.two_le))
  exact hcop.dvd_of_dvd_mul_left hdvd

theorem sq_dvd_T_eval_of_odd_prime_dvd {q : ℕ} (hq : q.Prime) (hodd : q ≠ 2) {u : ℤ}
    (hdvd : (q : ℤ) ∣ (T ℤ q).eval u) :
    (q : ℤ) ^ 2 ∣ (T ℤ q).eval u := by
  have hq_odd : Odd q := hq.odd_of_ne_two hodd
  rcases hq_odd with ⟨r, rfl⟩
  have hsub := odd_prime_dvd_T_eval_sub hq hodd u
  have hqu : ((2 * r + 1 : ℕ) : ℤ) ∣ u := (dvd_sub_right hdvd).mp hsub
  have hPhi_sub : u - 0 ∣ (Phi ℤ r).eval u - (Phi ℤ r).eval 0 := sub_dvd_eval_sub u 0 (Phi ℤ r)
  rw [sub_zero, Phi_eval_zero] at hPhi_sub
  have hq_Phi_sub : ((2 * r + 1 : ℕ) : ℤ) ∣
      (Phi ℤ r).eval u - (r : ℤ).negOnePow * (2 * (r : ℤ) + 1) := dvd_trans hqu hPhi_sub
  have hq_term : ((2 * r + 1 : ℕ) : ℤ) ∣ (r : ℤ).negOnePow * (2 * (r : ℤ) + 1) := by
    push_cast
    exact dvd_mul_left _ _
  have hq_Phi : ((2 * r + 1 : ℕ) : ℤ) ∣ (Phi ℤ r).eval u := (dvd_sub_left hq_term).mp hq_Phi_sub
  have hT := T_odd_eval_eq_mul_Phi_eval r u
  push_cast at hqu hq_Phi ⊢
  rw [hT, sq]
  exact mul_dvd_mul hqu hq_Phi

theorem not_sq_dvd_Phi_eval_of_dvd {r : ℕ} {u : ℤ}
    (h1 : 1 ≤ r) (hqu : (2 * (r : ℤ) + 1) ∣ u) :
    ¬ (2 * (r : ℤ) + 1) ^ 2 ∣ (Phi ℤ r).eval u := by
  intro hsq
  have h4 := four_mul_sq_dvd_Phi_eval_sub r u
  have hsq_u : (2 * (r : ℤ) + 1) ^ 2 ∣ 4 * u ^ 2 :=
    dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hqu 2) 4
  have hsq_sub : (2 * (r : ℤ) + 1) ^ 2 ∣
      (Phi ℤ r).eval u - (r : ℤ).negOnePow * (2 * (r : ℤ) + 1) :=
    dvd_trans hsq_u h4
  have hsq_term : (2 * (r : ℤ) + 1) ^ 2 ∣ (r : ℤ).negOnePow * (2 * (r : ℤ) + 1) :=
    (dvd_sub_right hsq).mp hsq_sub
  have hsq_self : (2 * (r : ℤ) + 1) ^ 2 ∣ 2 * (r : ℤ) + 1 :=
    (IsUnit.dvd_mul_left (Units.isUnit _)).mp hsq_term
  have hle := Int.le_of_dvd (by omega) hsq_self
  nlinarith

theorem sq_dvd_T_eval_sub_one_of_odd_prime_dvd {q : ℕ} (hq : q.Prime) (hodd : q ≠ 2) {u : ℤ}
    (hdvd : (q : ℤ) ∣ (T ℤ q).eval u - 1) :
    (q : ℤ) ^ 2 ∣ (T ℤ q).eval u - 1 := by
  have hq_odd : Odd q := hq.odd_of_ne_two hodd
  rcases hq_odd with ⟨r, rfl⟩
  have hsub := odd_prime_dvd_T_eval_sub hq hodd u
  have hqu : ((2 * r + 1 : ℕ) : ℤ) ∣ u - 1 := by
    have hdiff := dvd_sub hdvd hsub
    rwa [show (T ℤ ↑(2 * r + 1)).eval u - 1 - ((T ℤ ↑(2 * r + 1)).eval u - u) = u - 1 by ring]
      at hdiff
  have hM_sub : u - 1 ∣ (M ℤ r).eval u - (M ℤ r).eval 1 := sub_dvd_eval_sub u 1 (M ℤ r)
  rw [M_eval_one] at hM_sub
  have hq_M_sub : ((2 * r + 1 : ℕ) : ℤ) ∣ (M ℤ r).eval u - (2 * (r : ℤ) + 1) :=
    dvd_trans hqu hM_sub
  have hq_M : ((2 * r + 1 : ℕ) : ℤ) ∣ (M ℤ r).eval u := by
    have hq_self : ((2 * r + 1 : ℕ) : ℤ) ∣ 2 * (r : ℤ) + 1 := by push_cast; exact dvd_rfl
    exact (dvd_sub_left hq_self).mp hq_M_sub
  have hT := T_odd_eval_sub_one r u
  push_cast at hqu hq_M ⊢
  rw [hT]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hq_M 2) (u - 1)

theorem sq_dvd_T_eval_add_one_of_odd_prime_dvd {q : ℕ} (hq : q.Prime) (hodd : q ≠ 2) {u : ℤ}
    (hdvd : (q : ℤ) ∣ (T ℤ q).eval u + 1) :
    (q : ℤ) ^ 2 ∣ (T ℤ q).eval u + 1 := by
  have hq_odd : Odd q := hq.odd_of_ne_two hodd
  rcases hq_odd with ⟨r, rfl⟩
  have hsub := odd_prime_dvd_T_eval_sub hq hodd u
  have hqu : ((2 * r + 1 : ℕ) : ℤ) ∣ u + 1 := by
    have hdiff := dvd_sub hdvd hsub
    rwa [show (T ℤ ↑(2 * r + 1)).eval u + 1 - ((T ℤ ↑(2 * r + 1)).eval u - u) = u + 1 by ring]
      at hdiff
  have hP_sub : u - (-1) ∣ (P ℤ r).eval u - (P ℤ r).eval (-1) := sub_dvd_eval_sub u (-1) (P ℤ r)
  rw [sub_neg_eq_add, P_eval_neg_one] at hP_sub
  have hq_P_sub : ((2 * r + 1 : ℕ) : ℤ) ∣
      (P ℤ r).eval u - (r : ℤ).negOnePow * (2 * (r : ℤ) + 1) := dvd_trans hqu hP_sub
  have hq_term : ((2 * r + 1 : ℕ) : ℤ) ∣ (r : ℤ).negOnePow * (2 * (r : ℤ) + 1) := by
    push_cast
    exact dvd_mul_left _ _
  have hq_P : ((2 * r + 1 : ℕ) : ℤ) ∣ (P ℤ r).eval u := (dvd_sub_left hq_term).mp hq_P_sub
  have hT := T_odd_eval_add_one r u
  push_cast at hqu hq_P ⊢
  rw [hT]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hq_P 2) (u + 1)

theorem isCoprime_prime_of_not_dvd {p : ℕ} (hp : p.Prime) {z : ℤ} (hndvd : ¬ (p : ℤ) ∣ z) :
    IsCoprime (p : ℤ) z := by
  exact (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hndvd

theorem sq_dvd_of_sq_dvd_T_odd_eval {p r : ℕ} (hp : p.Prime) {u : ℤ}
    (hpu : (p : ℤ) ∣ u) (hndvd : ¬ (p : ℤ) ∣ 2 * (r : ℤ) + 1)
    (hsq : (p : ℤ) ^ 2 ∣ (T ℤ (2 * (r : ℤ) + 1)).eval u) :
    (p : ℤ) ^ 2 ∣ u := by
  rw [T_odd_eval_eq_mul_Phi_eval] at hsq
  have hnotPhi : ¬ (p : ℤ) ∣ (Phi ℤ r).eval u :=
    fun h => hndvd (dvd_two_mul_add_one_of_dvd_Phi_eval hpu h)
  have hcop : IsCoprime ((p : ℤ) ^ 2) ((Phi ℤ r).eval u) :=
    (isCoprime_prime_of_not_dvd hp hnotPhi).pow_left
  exact hcop.dvd_of_dvd_mul_right hsq

theorem sq_dvd_sub_one_of_sq_dvd_T_odd_eval_sub_one {p : ℕ} (hp : p.Prime) {r u : ℤ}
    (hpu : (p : ℤ) ∣ u - 1) (hndvd : ¬ (p : ℤ) ∣ 2 * r + 1)
    (hsq : (p : ℤ) ^ 2 ∣ (T ℤ (2 * r + 1)).eval u - 1) :
    (p : ℤ) ^ 2 ∣ u - 1 := by
  rw [T_odd_eval_sub_one] at hsq
  have hnotM : ¬ (p : ℤ) ∣ (M ℤ r).eval u :=
    fun h => hndvd (dvd_two_mul_add_one_of_dvd_M_eval hpu h)
  have hcop : IsCoprime ((p : ℤ) ^ 2) (((M ℤ r).eval u) ^ 2) :=
    (isCoprime_prime_of_not_dvd hp hnotM).pow
  exact hcop.dvd_of_dvd_mul_right hsq

theorem sq_dvd_add_one_of_sq_dvd_T_odd_eval_add_one {p : ℕ} (hp : p.Prime) {r u : ℤ}
    (hpu : (p : ℤ) ∣ u + 1) (hndvd : ¬ (p : ℤ) ∣ 2 * r + 1)
    (hsq : (p : ℤ) ^ 2 ∣ (T ℤ (2 * r + 1)).eval u + 1) :
    (p : ℤ) ^ 2 ∣ u + 1 := by
  rw [T_odd_eval_add_one] at hsq
  have hnotP : ¬ (p : ℤ) ∣ (P ℤ r).eval u :=
    fun h => hndvd (dvd_two_mul_add_one_of_dvd_P_eval hpu h)
  have hcop : IsCoprime ((p : ℤ) ^ 2) (((P ℤ r).eval u) ^ 2) :=
    (isCoprime_prime_of_not_dvd hp hnotP).pow
  exact hcop.dvd_of_dvd_mul_right hsq

theorem one_le_T_eval (n : ℤ) {u : ℤ} (hu : 1 ≤ u) :
    1 ≤ (T ℤ n).eval u := by
  rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have h := congr_arg (fun p : ℤ[X] => p.eval u) (T_even_sub_one_int m)
    simp only [eval_sub, eval_one, eval_mul, eval_ofNat, eval_pow, eval_X] at h
    have hnonneg : 0 ≤ 2 * (u ^ 2 - 1) * ((U ℤ (m - 1)).eval u) ^ 2 := by
      have : 0 ≤ u ^ 2 - 1 := by nlinarith
      positivity
    linarith
  · have h := T_odd_eval_sub_one m u
    have hnonneg : 0 ≤ (u - 1) * ((M ℤ m).eval u) ^ 2 := by
      have : 0 ≤ u - 1 := by linarith
      positivity
    linarith

theorem add_one_le_U_eval (n : ℕ) {u : ℤ} (hu : 1 ≤ u) :
    (n : ℤ) + 1 ≤ (U ℤ n).eval u := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp; linarith
  | more n ih0 _ =>
    have h := congr_arg (fun p : ℤ[X] => p.eval u) (U_eq_two_mul_T_add_U ℤ n)
    simp only [eval_add, eval_mul, eval_ofNat] at h
    have hT := one_le_T_eval ((n : ℤ) + 2) hu
    push_cast
    linarith

theorem self_le_T_odd_eval (r : ℕ) {u : ℤ} (hu : 1 ≤ u) :
    u ≤ (T ℤ (2 * (r : ℤ) + 1)).eval u := by
  rcases r with _ | r
  · simp
  · have h := T_odd_eval_sub_self (r + 1 : ℕ) u
    have hU1 := add_one_le_U_eval (r + 1) hu
    have hU0 := add_one_le_U_eval r hu
    rw [show ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) by push_cast; ring] at h
    have hnonneg : 0 ≤ 2 * (u ^ 2 - 1) * (U ℤ (r + 1 : ℕ)).eval u * (U ℤ r).eval u := by
      have : 0 ≤ u ^ 2 - 1 := by nlinarith
      have : 0 ≤ (U ℤ (r + 1 : ℕ)).eval u := by linarith
      have : 0 ≤ (U ℤ r).eval u := by linarith
      positivity
    linarith

theorem self_lt_T_odd_eval {r : ℕ} (hr : 1 ≤ r) {u : ℤ} (hu : 2 ≤ u) :
    u < (T ℤ (2 * (r : ℤ) + 1)).eval u := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have h := T_odd_eval_sub_self (s + 1 : ℕ) u
  have hu1 : 1 ≤ u := by linarith
  have hU1 := add_one_le_U_eval (s + 1) hu1
  have hU0 := add_one_le_U_eval s hu1
  rw [show ((s + 1 : ℕ) : ℤ) - 1 = (s : ℤ) by push_cast; ring] at h
  have hpos : 0 < 2 * (u ^ 2 - 1) * (U ℤ (s + 1 : ℕ)).eval u * (U ℤ s).eval u := by
    have : 0 < u ^ 2 - 1 := by nlinarith
    have : 0 < (U ℤ (s + 1 : ℕ)).eval u := by linarith
    have : 0 < (U ℤ s).eval u := by linarith
    positivity
  linarith

/-- An integer `z` is `p`-powerful if `p ∣ z → p^2 ∣ z`. -/
def IntPowerfulAt (p : ℕ) (z : ℤ) : Prop :=
  (p : ℤ) ∣ z → (p : ℤ) ^ 2 ∣ z

/-- `u - 1, u, u + 1` are all `p`-powerful. -/
def ConsecIntPowerfulAt (p : ℕ) (u : ℤ) : Prop :=
  IntPowerfulAt p (u - 1) ∧ IntPowerfulAt p u ∧ IntPowerfulAt p (u + 1)

theorem consecIntPowerfulAt_T_odd_prime {q : ℕ} (hq : q.Prime) (hodd : q ≠ 2) (u : ℤ) :
    ConsecIntPowerfulAt q ((T ℤ q).eval u) :=
  ⟨sq_dvd_T_eval_sub_one_of_odd_prime_dvd hq hodd,
   sq_dvd_T_eval_of_odd_prime_dvd hq hodd,
   sq_dvd_T_eval_add_one_of_odd_prime_dvd hq hodd⟩

theorem consecIntPowerfulAt_of_T_odd {p r : ℕ} (hp : p.Prime) {u : ℤ}
    (hndvd : ¬ (p : ℤ) ∣ 2 * (r : ℤ) + 1)
    (hT : ConsecIntPowerfulAt p ((T ℤ (2 * (r : ℤ) + 1)).eval u)) :
    ConsecIntPowerfulAt p u := by
  refine ⟨fun h1 => ?_, fun h0 => ?_, fun h2 => ?_⟩
  · apply sq_dvd_sub_one_of_sq_dvd_T_odd_eval_sub_one hp h1 hndvd
    exact hT.1 (dvd_trans h1 ⟨((M ℤ r).eval u) ^ 2, T_odd_eval_sub_one r u⟩)
  · apply sq_dvd_of_sq_dvd_T_odd_eval hp h0 hndvd
    exact hT.2.1 (dvd_trans h0 ⟨(Phi ℤ r).eval u, T_odd_eval_eq_mul_Phi_eval r u⟩)
  · apply sq_dvd_add_one_of_sq_dvd_T_odd_eval_add_one hp h2 hndvd
    exact hT.2.2 (dvd_trans h2 ⟨((P ℤ r).eval u) ^ 2, T_odd_eval_add_one r u⟩)

/-- Universal Chebyshev square-completion identity for `Phi`:
`(2 T_{r+1}(u) + T_{r-1}(u))^2 - T_{r-1}(u)^2 = 4 u^2 (Phi_r(u) + 1)`. -/
theorem four_mul_sq_mul_Phi_eval_add_one (r : ℕ) (u : ℤ) :
    4 * u ^ 2 * ((Phi ℤ r).eval u + 1) =
      (2 * (T ℤ ((r : ℤ) + 1)).eval u + (T ℤ ((r : ℤ) - 1)).eval u) ^ 2 -
        ((T ℤ ((r : ℤ) - 1)).eval u) ^ 2 := by
  have h1 := T_odd_eval_eq_mul_Phi_eval r u
  have h2 := congr_arg (fun p : ℤ[X] => p.eval u) (T_add_two ℤ ((r : ℤ) - 1))
  have h3 := congr_arg (fun p : ℤ[X] => p.eval u) (T_mul_T ℤ ((r : ℤ) + 1) (r : ℤ))
  simp only [eval_add, eval_sub, eval_mul, eval_ofNat, eval_X] at h2 h3
  rw [show (r : ℤ) - 1 + 2 = (r : ℤ) + 1 by ring, show (r : ℤ) - 1 + 1 = (r : ℤ) by ring] at h2
  rw [show (r : ℤ) + 1 + (r : ℤ) = 2 * (r : ℤ) + 1 by ring,
      show (r : ℤ) + 1 - (r : ℤ) = 1 by ring, T_one, eval_X] at h3
  linear_combination -4 * u * h1 - 4 * (T ℤ ((r : ℤ) + 1)).eval u * h2 - 4 * u * h3

/-- Explicit polynomial evaluation of `Phi ℤ 1`: `Phi_1(u) = 4 u^2 - 3`. -/
theorem Phi_one_eval (u : ℤ) : (Phi ℤ 1).eval u = 4 * u ^ 2 - 3 := by
  simp [Phi, show 2 * (1 : ℤ) = 2 by rfl, T_two]
  ring

/-- Explicit polynomial evaluation of `Phi ℤ 3`:
`Phi_3(u) = 64 u^6 - 112 u^4 + 56 u^2 - 7 = (8 u^3 - 7 u)^2 + 7 (u^2 - 1)`. -/
theorem Phi_three_eval_eq_sq_add (u : ℤ) :
    (Phi ℤ 3).eval u = (8 * u ^ 3 - 7 * u) ^ 2 + 7 * (u ^ 2 - 1) := by
  have h0 : (Phi ℤ 0).eval u = 1 := by simp [Phi]
  have h1 := congr_arg (fun p : ℤ[X] => p.eval u) (Phi_succ_add_Phi_int 0)
  have h2 := congr_arg (fun p : ℤ[X] => p.eval u) (Phi_succ_add_Phi_int 1)
  have h3 := congr_arg (fun p : ℤ[X] => p.eval u) (Phi_succ_add_Phi_int 2)
  have hU0 : (U ℤ 0).eval u = 1 := by simp
  have hU1 : (U ℤ 1).eval u = 2 * u := by simp
  have hU2 : (U ℤ 2).eval u = 4 * u ^ 2 - 1 := by simp [U_two]
  simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_ofNat] at h1 h2 h3
  push_cast at h1 h2 h3
  rw [h0, hU0] at h1
  rw [hU1] at h2
  rw [hU2] at h3
  linear_combination h3 - h2 + h1

/-- For `u ≥ 2`, `Phi_3(u)` lies strictly between `(8 u^3 - 7 u)^2` and `(8 u^3 - 7 u + 1)^2`,
hence is never an integer square. -/
theorem not_isSquare_Phi_three_eval {u : ℤ} (hu : 2 ≤ u) :
    ¬ IsSquare ((Phi ℤ 3).eval u) := by
  rw [Phi_three_eval_eq_sq_add]
  rintro ⟨s, hs⟩
  have hsq : s ^ 2 = (8 * u ^ 3 - 7 * u) ^ 2 + 7 * (u ^ 2 - 1) := by linarith
  have hlt1 : (8 * u ^ 3 - 7 * u) ^ 2 < (s.natAbs : ℤ) ^ 2 := by
    rw [Int.natAbs_sq, hsq]
    nlinarith [sq_nonneg (u - 2)]
  have hlt2 : (s.natAbs : ℤ) ^ 2 < (8 * u ^ 3 - 7 * u + 1) ^ 2 := by
    rw [Int.natAbs_sq, hsq]
    have : 0 ≤ (u - 2) * (8 * u ^ 2 + 9 * u + 4) := by
      have : 0 ≤ u - 2 := by linarith
      have : 0 ≤ 8 * u ^ 2 + 9 * u + 4 := by nlinarith
      positivity
    nlinarith
  have hpos1 : 0 ≤ 8 * u ^ 3 - 7 * u := by
    have : 0 ≤ u * (8 * u ^ 2 - 7) := by
      have : 0 ≤ 8 * u ^ 2 - 7 := by nlinarith
      positivity
    linarith
  have hpos2 : 0 ≤ (s.natAbs : ℤ) := Int.natCast_nonneg _
  have h1 : 8 * u ^ 3 - 7 * u < (s.natAbs : ℤ) := by nlinarith
  have h2 : (s.natAbs : ℤ) < 8 * u ^ 3 - 7 * u + 1 := by nlinarith
  linarith

/-- Universal consecutive product identity for `Phi`:
`u^2 * Phi_r(u) * Phi_{r+1}(u) = T_{2(r+1)}(u)^2 + (u^2 - 1)`. -/
theorem sq_mul_Phi_eval_mul_Phi_succ_eval (r : ℕ) (u : ℤ) :
    u ^ 2 * (Phi ℤ r).eval u * (Phi ℤ (r + 1)).eval u =
      ((T ℤ (2 * ((r : ℤ) + 1))).eval u) ^ 2 + (u ^ 2 - 1) := by
  have h1 := T_odd_eval_eq_mul_Phi_eval r u
  have h2 := T_odd_eval_eq_mul_Phi_eval (r + 1) u
  have h3 := congr_arg (fun p : ℤ[X] => p.eval u) (T_mul_T ℤ (2 * ((r : ℤ) + 1) + 1) (2 * (r : ℤ) + 1))
  have h4 := congr_arg (fun p : ℤ[X] => p.eval u) (T_mul_T ℤ (2 * ((r : ℤ) + 1)) (2 * ((r : ℤ) + 1)))
  push_cast at h2
  simp only [eval_add, eval_mul, eval_ofNat] at h3 h4
  rw [show 2 * ((r : ℤ) + 1) + 1 + (2 * (r : ℤ) + 1) = 4 * ((r : ℤ) + 1) by ring,
      show 2 * ((r : ℤ) + 1) + 1 - (2 * (r : ℤ) + 1) = 2 by ring, T_two] at h3
  rw [show 2 * ((r : ℤ) + 1) + 2 * ((r : ℤ) + 1) = 4 * ((r : ℤ) + 1) by ring,
      sub_self, T_zero] at h4
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] at h3 h4
  linarith [congr_arg (· * (T ℤ (2 * ((r : ℤ) + 1) + 1)).eval u) h1,
    congr_arg (u * (Phi ℤ r).eval u * ·) h2, h3, h4]

/-- Universal next-consecutive product identity for `Phi` in `ℤ[X]`:
`Phi_r(X) * Phi_{r+2}(X) = Phi_{r+1}(X)^2 + 4 * (X^2 - 1)`. -/
theorem Phi_mul_Phi_add_two_int (r : ℕ) :
    Phi ℤ r * Phi ℤ (r + 2) = Phi ℤ (r + 1) ^ 2 + 4 * (X ^ 2 - 1) := by
  have hne : (2 * X ^ 2 : ℤ[X]) ≠ 0 := by
    intro h
    have := congr_arg (fun p : ℤ[X] => p.eval 1) h
    simp at this
  apply mul_left_cancel₀ hne
  have h0 := X_mul_Phi ℤ r
  have h1 := X_mul_Phi ℤ (r + 1)
  have h2 := X_mul_Phi ℤ (r + 2)
  have h3 := T_mul_T ℤ (2 * ((r : ℤ) + 2) + 1) (2 * (r : ℤ) + 1)
  have h4 := T_mul_T ℤ (2 * ((r : ℤ) + 1) + 1) (2 * ((r : ℤ) + 1) + 1)
  have h5 := T_mul_T ℤ 2 2
  push_cast at h1 h2
  rw [show 2 * ((r : ℤ) + 2) + 1 + (2 * (r : ℤ) + 1) = 4 * (r : ℤ) + 6 by ring,
      show 2 * ((r : ℤ) + 2) + 1 - (2 * (r : ℤ) + 1) = 4 by ring] at h3
  rw [show 2 * ((r : ℤ) + 1) + 1 + (2 * ((r : ℤ) + 1) + 1) = 4 * (r : ℤ) + 6 by ring,
      sub_self, T_zero] at h4
  rw [show (2 : ℤ) + 2 = 4 by rfl, sub_self, T_zero, T_two] at h5
  linear_combination 2 * X * Phi ℤ (r + 2) * h0 + 2 * T ℤ (2 * (r : ℤ) + 1) * h2 -
      2 * (X * Phi ℤ (r + 1) + T ℤ (2 * ((r : ℤ) + 1) + 1)) * h1 + h3 - h4 - h5

/-- Pointwise evaluation of `Phi_mul_Phi_add_two_int`:
`Phi_r(u) * Phi_{r+2}(u) = Phi_{r+1}(u)^2 + 4 * (u^2 - 1)`. -/
theorem Phi_eval_mul_Phi_add_two_eval (r : ℕ) (u : ℤ) :
    (Phi ℤ r).eval u * (Phi ℤ (r + 2)).eval u =
      ((Phi ℤ (r + 1)).eval u) ^ 2 + 4 * (u ^ 2 - 1) := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u) (Phi_mul_Phi_add_two_int r)
  simpa using h

/-- Explicit polynomial evaluation of `Phi ℤ 2`:
`Phi_2(u) = (4 u^2 - 3)^2 + 4 (u^2 - 1)`. -/
theorem Phi_two_eval_eq_sq_add (u : ℤ) :
    (Phi ℤ 2).eval u = (4 * u ^ 2 - 3) ^ 2 + 4 * (u ^ 2 - 1) := by
  have h := Phi_eval_mul_Phi_add_two_eval 0 u
  have h0 : (Phi ℤ 0).eval u = 1 := by simp [Phi]
  rw [h0, one_mul, Phi_one_eval] at h
  exact h

/-- For `u ≥ 2`, `Phi_1(u) = 4 u^2 - 3` lies strictly between `(2 u - 1)^2` and `(2 u)^2`,
hence is never an integer square. -/
theorem not_isSquare_Phi_one_eval {u : ℤ} (hu : 2 ≤ u) :
    ¬ IsSquare ((Phi ℤ 1).eval u) := by
  rw [Phi_one_eval]
  rintro ⟨s, hs⟩
  have hsq : (s.natAbs : ℤ) ^ 2 = 4 * u ^ 2 - 3 := by
    rw [Int.natAbs_sq]
    linarith
  have hpos1 : 0 ≤ 2 * u - 1 := by linarith
  have hpos2 : 0 ≤ (s.natAbs : ℤ) := Int.natCast_nonneg _
  have h1 : 2 * u - 1 < (s.natAbs : ℤ) := by nlinarith
  have h2 : (s.natAbs : ℤ) < 2 * u := by nlinarith
  linarith

/-- For `u ≥ 2`, `Phi_2(u)` lies strictly between `(4 u^2 - 3)^2` and `(4 u^2 - 2)^2`,
hence is never an integer square. -/
theorem not_isSquare_Phi_two_eval {u : ℤ} (hu : 2 ≤ u) :
    ¬ IsSquare ((Phi ℤ 2).eval u) := by
  rw [Phi_two_eval_eq_sq_add]
  rintro ⟨s, hs⟩
  have hsq : (s.natAbs : ℤ) ^ 2 = (4 * u ^ 2 - 3) ^ 2 + 4 * (u ^ 2 - 1) := by
    rw [Int.natAbs_sq]
    linarith
  have hpos1 : 0 ≤ 4 * u ^ 2 - 3 := by nlinarith
  have hpos2 : 0 ≤ (s.natAbs : ℤ) := Int.natCast_nonneg _
  have h1 : 4 * u ^ 2 - 3 < (s.natAbs : ℤ) := by nlinarith
  have h2 : (s.natAbs : ℤ) < 4 * u ^ 2 - 2 := by nlinarith
  linarith

/-- For `u ≥ 2` and any `r : ℕ`, the consecutive product `Phi_r(u) * Phi_{r+1}(u)` is never
an integer square. -/
theorem not_isSquare_Phi_eval_mul_Phi_succ_eval (r : ℕ) {u : ℤ} (hu : 2 ≤ u) :
    ¬ IsSquare ((Phi ℤ r).eval u * (Phi ℤ (r + 1)).eval u) := by
  rintro ⟨s, hs⟩
  have hid := sq_mul_Phi_eval_mul_Phi_succ_eval r u
  have hsq : ((u * s).natAbs : ℤ) ^ 2 =
      ((T ℤ (2 * ((r : ℤ) + 1))).eval u) ^ 2 + (u ^ 2 - 1) := by
    rw [Int.natAbs_sq]
    linear_combination hid - u ^ 2 * hs
  have hTeven := congr_arg (fun p : ℤ[X] => p.eval u) (T_even_sub_one_int ((r : ℤ) + 1))
  simp only [eval_sub, eval_one, eval_mul, eval_ofNat, eval_pow, eval_X, add_sub_cancel_right] at hTeven
  have hU := add_one_le_U_eval r (by linarith : 1 ≤ u)
  have hU2 : 1 ≤ ((U ℤ (r : ℤ)).eval u) ^ 2 := by nlinarith
  have hT_lb : 2 * u ^ 2 - 1 ≤ (T ℤ (2 * ((r : ℤ) + 1))).eval u := by
    have : 2 * (u ^ 2 - 1) * 1 ≤ 2 * (u ^ 2 - 1) * ((U ℤ (r : ℤ)).eval u) ^ 2 := by
      have : 0 ≤ 2 * (u ^ 2 - 1) := by nlinarith
      nlinarith
    linarith
  have hpos1 : 0 ≤ (T ℤ (2 * ((r : ℤ) + 1))).eval u := by nlinarith
  have hpos2 : 0 ≤ ((u * s).natAbs : ℤ) := Int.natCast_nonneg _
  have h1 : (T ℤ (2 * ((r : ℤ) + 1))).eval u < ((u * s).natAbs : ℤ) := by nlinarith
  have h2 : ((u * s).natAbs : ℤ) < (T ℤ (2 * ((r : ℤ) + 1))).eval u + 1 := by nlinarith
  linarith

/-- Difference identity `u * (Phi_{r+1}(u) - Phi_r(u)) = 2 (u^2 - 1) U_{2r+1}(u)`. -/
theorem mul_Phi_succ_eval_sub_Phi_eval (r : ℕ) (u : ℤ) :
    u * ((Phi ℤ (r + 1)).eval u - (Phi ℤ r).eval u) =
      2 * (u ^ 2 - 1) * (U ℤ (2 * (r : ℤ) + 1)).eval u := by
  have h0 := T_odd_eval_eq_mul_Phi_eval r u
  have h1 := T_odd_eval_eq_mul_Phi_eval (r + 1) u
  have h2 := congr_arg (fun p : ℤ[X] => p.eval u) (T_add_two ℤ (2 * (r : ℤ) + 1))
  have h3 := congr_arg (fun p : ℤ[X] => p.eval u) (T_eq_X_mul_U_sub_U ℤ (2 * (r : ℤ)))
  have h4 := congr_arg (fun p : ℤ[X] => p.eval u) (T_eq_U_sub_X_mul_U ℤ (2 * (r : ℤ) + 1))
  push_cast at h1
  simp only [eval_sub, eval_mul, eval_X, eval_ofNat] at h2 h3 h4
  rw [show 2 * (r : ℤ) + 1 + 2 = 2 * ((r : ℤ) + 1) + 1 by ring,
      show 2 * (r : ℤ) + 1 + 1 = 2 * (r : ℤ) + 2 by ring] at h2
  rw [show 2 * (r : ℤ) + 1 - 1 = 2 * (r : ℤ) by ring] at h4
  linear_combination -h1 + h0 + h2 + 2 * u * h3 - 2 * h4

/-- Monotonicity of `Phi_r(u)` in `r` for `u ≥ 1`. -/
theorem Phi_eval_le_Phi_succ_eval (r : ℕ) {u : ℤ} (hu : 1 ≤ u) :
    (Phi ℤ r).eval u ≤ (Phi ℤ (r + 1)).eval u := by
  have hid := mul_Phi_succ_eval_sub_Phi_eval r u
  have hU := add_one_le_U_eval (2 * r + 1) hu
  push_cast at hU
  have hnonneg : 0 ≤ u * ((Phi ℤ (r + 1)).eval u - (Phi ℤ r).eval u) := by
    rw [hid]
    have : 0 ≤ 2 * (u ^ 2 - 1) := by nlinarith
    have : 0 ≤ (U ℤ (2 * (r : ℤ) + 1)).eval u := by linarith
    positivity
  nlinarith

/-- Lower bound `4 u^2 - 3 ≤ Phi_{r+1}(u)` for all `r : ℕ` and `u ≥ 1`. -/
theorem four_mul_sq_sub_three_le_Phi_succ_eval (r : ℕ) {u : ℤ} (hu : 1 ≤ u) :
    4 * u ^ 2 - 3 ≤ (Phi ℤ (r + 1)).eval u := by
  induction r with
  | zero =>
    rw [Phi_one_eval]
  | succ r ih =>
    exact le_trans ih (Phi_eval_le_Phi_succ_eval (r + 1) hu)

/-- For `u ≥ 2` and any `r : ℕ`, the next-consecutive product `Phi_r(u) * Phi_{r+2}(u)` is never
an integer square. -/
theorem not_isSquare_Phi_eval_mul_Phi_add_two_eval (r : ℕ) {u : ℤ} (hu : 2 ≤ u) :
    ¬ IsSquare ((Phi ℤ r).eval u * (Phi ℤ (r + 2)).eval u) := by
  rintro ⟨s, hs⟩
  have hid := Phi_eval_mul_Phi_add_two_eval r u
  have hsq : (s.natAbs : ℤ) ^ 2 = ((Phi ℤ (r + 1)).eval u) ^ 2 + 4 * (u ^ 2 - 1) := by
    rw [Int.natAbs_sq]
    linarith
  have hlb := four_mul_sq_sub_three_le_Phi_succ_eval r (by linarith : 1 ≤ u)
  have hpos1 : 0 ≤ (Phi ℤ (r + 1)).eval u := by nlinarith
  have hpos2 : 0 ≤ (s.natAbs : ℤ) := Int.natCast_nonneg _
  have h1 : (Phi ℤ (r + 1)).eval u < (s.natAbs : ℤ) := by nlinarith
  have h2 : (s.natAbs : ℤ) < (Phi ℤ (r + 1)).eval u + 1 := by nlinarith
  linarith

/-- Halving factorization of `Phi_{2m}(X) + 1` in `ℤ[X]`:
`Phi_{2m}(X) + 1 = 2 * Phi_m(X) * T_{2m}(X)`. -/
theorem Phi_two_mul_add_one_int (m : ℕ) :
    Phi ℤ (2 * m) + 1 = 2 * Phi ℤ m * T ℤ (2 * (m : ℤ)) := by
  have hne : (X : ℤ[X]) ≠ 0 := X_ne_zero
  apply mul_left_cancel₀ hne
  have h1 := X_mul_Phi ℤ (2 * m)
  have h2 := X_mul_Phi ℤ m
  have h3 := T_mul_T ℤ (2 * (m : ℤ) + 1) (2 * (m : ℤ))
  push_cast at h1
  rw [show 2 * (m : ℤ) + 1 + 2 * (m : ℤ) = 2 * (2 * (m : ℤ)) + 1 by ring,
      show 2 * (m : ℤ) + 1 - 2 * (m : ℤ) = 1 by ring, T_one] at h3
  linear_combination h1 - 2 * T ℤ (2 * (m : ℤ)) * h2 - h3

/-- Halving factorization of `Phi_{2n+1}(X) + 1` in `ℤ[X]`:
`Phi_{2n+1}(X) + 1 = 2 * T_{2n+2}(X) * Phi_n(X)`. -/
theorem Phi_two_mul_add_one_add_one_int (n : ℕ) :
    Phi ℤ (2 * n + 1) + 1 = 2 * T ℤ (2 * (n : ℤ) + 2) * Phi ℤ n := by
  have hne : (X : ℤ[X]) ≠ 0 := X_ne_zero
  apply mul_left_cancel₀ hne
  have h1 := X_mul_Phi ℤ (2 * n + 1)
  have h2 := X_mul_Phi ℤ n
  have h3 := T_mul_T ℤ (2 * (n : ℤ) + 2) (2 * (n : ℤ) + 1)
  push_cast at h1
  rw [show 2 * (n : ℤ) + 2 + (2 * (n : ℤ) + 1) = 2 * (2 * (n : ℤ) + 1) + 1 by ring,
      show 2 * (n : ℤ) + 2 - (2 * (n : ℤ) + 1) = 1 by ring, T_one] at h3
  linear_combination h1 - 2 * T ℤ (2 * (n : ℤ) + 2) * h2 - h3

/-- Universal square-sum decomposition of `X^2 * Phi_{2n}(X)` in `ℤ[X]`:
`X^2 * Phi_{2n}(X) = (X * Phi_n(X))^2 + (X^2 - 1) * U_{2n-1}(X)^2`. -/
theorem X_sq_mul_Phi_two_mul_int (n : ℕ) :
    X ^ 2 * Phi ℤ (2 * n) = (X * Phi ℤ n) ^ 2 + (X ^ 2 - 1) * U ℤ (2 * (n : ℤ) - 1) ^ 2 := by
  have hne : (2 : ℤ[X]) ≠ 0 := two_ne_zero
  apply mul_left_cancel₀ hne
  have h0 := X_mul_Phi ℤ (2 * n)
  have h1 := X_mul_Phi ℤ n
  have h2 := T_add_two ℤ (4 * (n : ℤ))
  have h3 := T_mul_T ℤ (2 * (n : ℤ) + 1) (2 * (n : ℤ) + 1)
  have h4 := T_even_sub_one_int (2 * (n : ℤ))
  push_cast at h0
  rw [show 2 * (2 * (n : ℤ)) + 1 = 4 * (n : ℤ) + 1 by ring] at h0
  rw [show 2 * (n : ℤ) + 1 + (2 * (n : ℤ) + 1) = 4 * (n : ℤ) + 2 by ring,
      sub_self, T_zero] at h3
  rw [show 2 * (2 * (n : ℤ)) = 4 * (n : ℤ) by ring] at h4
  linear_combination 2 * X * h0 - 2 * (X * Phi ℤ n + T ℤ (2 * (n : ℤ) + 1)) * h1 - h2 - h3 + h4

/-- Universal square-sum decomposition of `X^2 * Phi_{2n+1}(X)` in `ℤ[X]`:
`X^2 * Phi_{2n+1}(X) = (X * Phi_n(X))^2 + (X^2 - 1) * U_{2n+1}(X)^2`. -/
theorem X_sq_mul_Phi_two_mul_add_one_int (n : ℕ) :
    X ^ 2 * Phi ℤ (2 * n + 1) = (X * Phi ℤ n) ^ 2 + (X ^ 2 - 1) * U ℤ (2 * (n : ℤ) + 1) ^ 2 := by
  have hne : (2 : ℤ[X]) ≠ 0 := two_ne_zero
  apply mul_left_cancel₀ hne
  have h0 := X_mul_Phi ℤ (2 * n + 1)
  have h1 := X_mul_Phi ℤ n
  have h2 := T_add_two ℤ (4 * (n : ℤ) + 2)
  have h3 := T_mul_T ℤ (2 * (n : ℤ) + 1) (2 * (n : ℤ) + 1)
  have h4 := T_even_sub_one_int (2 * (n : ℤ) + 2)
  push_cast at h0
  rw [show 2 * (2 * (n : ℤ) + 1) + 1 = 4 * (n : ℤ) + 3 by ring] at h0
  rw [show 4 * (n : ℤ) + 2 + 2 = 4 * (n : ℤ) + 4 by ring,
      show 4 * (n : ℤ) + 2 + 1 = 4 * (n : ℤ) + 3 by ring] at h2
  rw [show 2 * (n : ℤ) + 1 + (2 * (n : ℤ) + 1) = 4 * (n : ℤ) + 2 by ring,
      sub_self, T_zero] at h3
  rw [show 2 * (2 * (n : ℤ) + 2) = 4 * (n : ℤ) + 4 by ring,
      show 2 * (n : ℤ) + 2 - 1 = 2 * (n : ℤ) + 1 by ring] at h4
  linear_combination 2 * X * h0 - 2 * (X * Phi ℤ n + T ℤ (2 * (n : ℤ) + 1)) * h1 - h2 - h3 + h4

/-- If `a ≠ 0` and `a^2 * z` is a square in `ℤ`, then `z` is a square in `ℤ`. -/
theorem isSquare_of_mul_sq_eq_sq {a z : ℤ} (ha : a ≠ 0) (h : IsSquare (a ^ 2 * z)) :
    IsSquare z := by
  rcases h with ⟨S, hS⟩
  have hdvd2 : a.natAbs ^ 2 ∣ S.natAbs ^ 2 := by
    rw [← Int.natCast_dvd_natCast]
    push_cast
    rw [sq_abs, sq_abs]
    exact ⟨z, by linear_combination -hS⟩
  have hdvd : a ∣ S := by
    rw [← Int.natAbs_dvd_natAbs]
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdvd2
  rcases hdvd with ⟨k, rfl⟩
  refine ⟨k, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 ha)
  linear_combination hS

/-- For any `u ≥ 2` and `r : ℕ`, the product of consecutive odd Chebyshev values
`T_{2r+1}(u) * T_{2(r+1)+1}(u)` is never a square (so they never share the same squarefree part). -/
theorem not_isSquare_T_odd_eval_mul_T_odd_succ_eval (r : ℕ) {u : ℤ} (hu : 2 ≤ u) :
    ¬ IsSquare ((T ℤ (2 * (r : ℤ) + 1)).eval u * (T ℤ (2 * ((r : ℤ) + 1) + 1)).eval u) := by
  intro hsq
  have h1 := T_odd_eval_eq_mul_Phi_eval r u
  have h2 := T_odd_eval_eq_mul_Phi_eval (r + 1) u
  push_cast at h2
  have hmul : (T ℤ (2 * (r : ℤ) + 1)).eval u * (T ℤ (2 * ((r : ℤ) + 1) + 1)).eval u =
      u ^ 2 * ((Phi ℤ r).eval u * (Phi ℤ (r + 1)).eval u) := by
    linear_combination (T ℤ (2 * ((r : ℤ) + 1) + 1)).eval u * h1 + u * (Phi ℤ r).eval u * h2
  rw [hmul] at hsq
  exact not_isSquare_Phi_eval_mul_Phi_succ_eval r hu
    (isSquare_of_mul_sq_eq_sq (by linarith) hsq)

/-- For any `u ≥ 2` and `r : ℕ`, the product of next-consecutive odd Chebyshev values
`T_{2r+1}(u) * T_{2(r+2)+1}(u)` is never a square. -/
theorem not_isSquare_T_odd_eval_mul_T_odd_add_two_eval (r : ℕ) {u : ℤ} (hu : 2 ≤ u) :
    ¬ IsSquare ((T ℤ (2 * (r : ℤ) + 1)).eval u * (T ℤ (2 * ((r : ℤ) + 2) + 1)).eval u) := by
  intro hsq
  have h1 := T_odd_eval_eq_mul_Phi_eval r u
  have h2 := T_odd_eval_eq_mul_Phi_eval (r + 2) u
  push_cast at h2
  have hmul : (T ℤ (2 * (r : ℤ) + 1)).eval u * (T ℤ (2 * ((r : ℤ) + 2) + 1)).eval u =
      u ^ 2 * ((Phi ℤ r).eval u * (Phi ℤ (r + 2)).eval u) := by
    linear_combination (T ℤ (2 * ((r : ℤ) + 2) + 1)).eval u * h1 + u * (Phi ℤ r).eval u * h2
  rw [hmul] at hsq
  exact not_isSquare_Phi_eval_mul_Phi_add_two_eval r hu
    (isSquare_of_mul_sq_eq_sq (by linarith) hsq)

/-- If `c ≠ 0`, `u ≥ 2`, and `c * u` is a square, then `c * T_3(u)` is never a square. -/
theorem not_isSquare_mul_T_three_eval {u c : ℤ} (hu : 2 ≤ u) (hc : c ≠ 0)
    (hcu : IsSquare (c * u)) :
    ¬ IsSquare (c * (T ℤ 3).eval u) := by
  rcases hcu with ⟨a, ha⟩
  have hne : a ≠ 0 := by
    intro h0
    subst h0
    have : c * u = 0 := by linarith
    rcases mul_eq_zero.mp this with rfl | rfl
    · exact hc rfl
    · linarith
  intro hsq
  have hT := T_odd_eval_eq_mul_Phi_eval 1 u
  rw [show 2 * ((1 : ℕ) : ℤ) + 1 = 3 by rfl] at hT
  have hmul : c * (T ℤ 3).eval u = a ^ 2 * (Phi ℤ 1).eval u := by
    linear_combination c * hT + (Phi ℤ 1).eval u * ha
  rw [hmul] at hsq
  exact not_isSquare_Phi_one_eval hu (isSquare_of_mul_sq_eq_sq hne hsq)

/-- If `c ≠ 0`, `u ≥ 2`, and `c * u` is a square, then `c * T_5(u)` is never a square. -/
theorem not_isSquare_mul_T_five_eval {u c : ℤ} (hu : 2 ≤ u) (hc : c ≠ 0)
    (hcu : IsSquare (c * u)) :
    ¬ IsSquare (c * (T ℤ 5).eval u) := by
  rcases hcu with ⟨a, ha⟩
  have hne : a ≠ 0 := by
    intro h0
    subst h0
    have : c * u = 0 := by linarith
    rcases mul_eq_zero.mp this with rfl | rfl
    · exact hc rfl
    · linarith
  intro hsq
  have hT := T_odd_eval_eq_mul_Phi_eval 2 u
  rw [show 2 * ((2 : ℕ) : ℤ) + 1 = 5 by rfl] at hT
  have hmul : c * (T ℤ 5).eval u = a ^ 2 * (Phi ℤ 2).eval u := by
    linear_combination c * hT + (Phi ℤ 2).eval u * ha
  rw [hmul] at hsq
  exact not_isSquare_Phi_two_eval hu (isSquare_of_mul_sq_eq_sq hne hsq)

/-- If `c ≠ 0`, `u ≥ 2`, and `c * u` is a square, then `c * T_7(u)` is never a square
(in particular, for `u = 8` and `c = 2`, `2 * T_7(8)` is not a square, so `T_7(8)` is not of the
form `2 * y^2`). -/
theorem not_isSquare_mul_T_seven_eval {u c : ℤ} (hu : 2 ≤ u) (hc : c ≠ 0)
    (hcu : IsSquare (c * u)) :
    ¬ IsSquare (c * (T ℤ 7).eval u) := by
  rcases hcu with ⟨a, ha⟩
  have hne : a ≠ 0 := by
    intro h0
    subst h0
    have : c * u = 0 := by linarith
    rcases mul_eq_zero.mp this with rfl | rfl
    · exact hc rfl
    · linarith
  intro hsq
  have hT := T_odd_eval_eq_mul_Phi_eval 3 u
  rw [show 2 * ((3 : ℕ) : ℤ) + 1 = 7 by rfl] at hT
  have hmul : c * (T ℤ 7).eval u = a ^ 2 * (Phi ℤ 3).eval u := by
    linear_combination c * hT + (Phi ℤ 3).eval u * ha
  rw [hmul] at hsq
  exact not_isSquare_Phi_three_eval hu (isSquare_of_mul_sq_eq_sq hne hsq)

/-- Odd-index `U_{2n+1}(X)` factors in `ℤ[X]` as `X * (U_{2n}(X) + Phi_n(X))`. -/
theorem U_two_mul_add_one_eq_X_mul (n : ℕ) :
    U ℤ (2 * (n : ℤ) + 1) = X * (U ℤ (2 * (n : ℤ)) + Phi ℤ n) := by
  have h1 := X_mul_Phi ℤ n
  have h2 := T_eq_U_sub_X_mul_U ℤ (2 * (n : ℤ) + 1)
  rw [show 2 * (n : ℤ) + 1 - 1 = 2 * (n : ℤ) by ring] at h2
  linear_combination -h1 - h2

/-- Odd-index `U_{2n-1}(X)` factors in `ℤ[X]` as `X * (U_{2n}(X) - Phi_n(X))`. -/
theorem U_two_mul_sub_one_eq_X_mul (n : ℕ) :
    U ℤ (2 * (n : ℤ) - 1) = X * (U ℤ (2 * (n : ℤ)) - Phi ℤ n) := by
  have h1 := X_mul_Phi ℤ n
  have h2 := T_eq_X_mul_U_sub_U ℤ (2 * (n : ℤ) - 1)
  rw [show 2 * (n : ℤ) - 1 + 2 = 2 * (n : ℤ) + 1 by ring,
      show 2 * (n : ℤ) - 1 + 1 = 2 * (n : ℤ) by ring] at h2
  linear_combination h1 + h2

/-- Denominator-free square-sum identity for `Phi_{2n}(X)` in `ℤ[X]`:
`Phi_{2n}(X) = Phi_n(X)^2 + (X^2 - 1) * (U_{2n}(X) - Phi_n(X))^2`. -/
theorem Phi_two_mul_eq_sq_add_int (n : ℕ) :
    Phi ℤ (2 * n) = Phi ℤ n ^ 2 + (X ^ 2 - 1) * (U ℤ (2 * (n : ℤ)) - Phi ℤ n) ^ 2 := by
  have hne : (X ^ 2 : ℤ[X]) ≠ 0 := pow_ne_zero 2 X_ne_zero
  apply mul_left_cancel₀ hne
  have h1 := X_sq_mul_Phi_two_mul_int n
  have h2 := U_two_mul_sub_one_eq_X_mul n
  linear_combination h1 + (X ^ 2 - 1) * (U ℤ (2 * (n : ℤ) - 1) + X * (U ℤ (2 * (n : ℤ)) - Phi ℤ n)) * h2

/-- Denominator-free square-sum identity for `Phi_{2n+1}(X)` in `ℤ[X]`:
`Phi_{2n+1}(X) = Phi_n(X)^2 + (X^2 - 1) * (U_{2n}(X) + Phi_n(X))^2`. -/
theorem Phi_two_mul_add_one_eq_sq_add_int (n : ℕ) :
    Phi ℤ (2 * n + 1) = Phi ℤ n ^ 2 + (X ^ 2 - 1) * (U ℤ (2 * (n : ℤ)) + Phi ℤ n) ^ 2 := by
  have hne : (X ^ 2 : ℤ[X]) ≠ 0 := pow_ne_zero 2 X_ne_zero
  apply mul_left_cancel₀ hne
  have h1 := X_sq_mul_Phi_two_mul_add_one_int n
  have h2 := U_two_mul_add_one_eq_X_mul n
  linear_combination h1 + (X ^ 2 - 1) * (U ℤ (2 * (n : ℤ) + 1) + X * (U ℤ (2 * (n : ℤ)) + Phi ℤ n)) * h2

/-- Universal polynomial Bezout identity in `ℤ[X]`:
`Phi_n(X)^2 - (X^2 - 1) * (U_{2n}(X) + Phi_n(X)) * (U_{2n}(X) - Phi_n(X)) = 1`. -/
theorem Phi_sq_sub_mul_U_two_mul_add_Phi_mul_sub_Phi_int (n : ℕ) :
    Phi ℤ n ^ 2 - (X ^ 2 - 1) * (U ℤ (2 * (n : ℤ)) + Phi ℤ n) * (U ℤ (2 * (n : ℤ)) - Phi ℤ n) = 1 := by
  have h1 := X_mul_Phi ℤ n
  have h2 := T_sq_sub_mul_U_sq_int (2 * (n : ℤ) + 1)
  rw [show 2 * (n : ℤ) + 1 - 1 = 2 * (n : ℤ) by ring] at h2
  linear_combination (T ℤ (2 * (n : ℤ) + 1) + X * Phi ℤ n) * h1 + h2

/-- Pointwise coprimality of `Phi_n(u)` and `U_{2n}(u) - Phi_n(u)` for all `n : ℕ` and `u : ℤ`. -/
theorem isCoprime_Phi_eval_U_two_mul_sub_Phi_eval (n : ℕ) (u : ℤ) :
    IsCoprime ((Phi ℤ n).eval u) ((U ℤ (2 * (n : ℤ))).eval u - (Phi ℤ n).eval u) := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u)
    (Phi_sq_sub_mul_U_two_mul_add_Phi_mul_sub_Phi_int n)
  simp only [eval_sub, eval_add, eval_pow, eval_mul, eval_X, eval_one] at h
  refine ⟨(Phi ℤ n).eval u, -(u ^ 2 - 1) * ((U ℤ (2 * (n : ℤ))).eval u + (Phi ℤ n).eval u), ?_⟩
  linear_combination h

/-- Pointwise coprimality of `Phi_n(u)` and `U_{2n}(u) + Phi_n(u)` for all `n : ℕ` and `u : ℤ`. -/
theorem isCoprime_Phi_eval_U_two_mul_add_Phi_eval (n : ℕ) (u : ℤ) :
    IsCoprime ((Phi ℤ n).eval u) ((U ℤ (2 * (n : ℤ))).eval u + (Phi ℤ n).eval u) := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u)
    (Phi_sq_sub_mul_U_two_mul_add_Phi_mul_sub_Phi_int n)
  simp only [eval_sub, eval_add, eval_pow, eval_mul, eval_X, eval_one] at h
  refine ⟨(Phi ℤ n).eval u, -(u ^ 2 - 1) * ((U ℤ (2 * (n : ℤ))).eval u - (Phi ℤ n).eval u), ?_⟩
  linear_combination h

/-- Denominator-free factorization of `Phi_{2n}(X) - 1` in `ℤ[X]`:
`Phi_{2n}(X) - 1 = 2 * (X^2 - 1) * U_{2n}(X) * (U_{2n}(X) - Phi_n(X))`. -/
theorem Phi_two_mul_sub_one_int (n : ℕ) :
    Phi ℤ (2 * n) - 1 = 2 * (X ^ 2 - 1) * U ℤ (2 * (n : ℤ)) * (U ℤ (2 * (n : ℤ)) - Phi ℤ n) := by
  have h1 := Phi_two_mul_eq_sq_add_int n
  have h2 := Phi_sq_sub_mul_U_two_mul_add_Phi_mul_sub_Phi_int n
  linear_combination h1 + h2

/-- Denominator-free factorization of `Phi_{2n+1}(X) - 1` in `ℤ[X]`:
`Phi_{2n+1}(X) - 1 = 2 * (X^2 - 1) * U_{2n}(X) * (U_{2n}(X) + Phi_n(X))`. -/
theorem Phi_two_mul_add_one_sub_one_int (n : ℕ) :
    Phi ℤ (2 * n + 1) - 1 = 2 * (X ^ 2 - 1) * U ℤ (2 * (n : ℤ)) * (U ℤ (2 * (n : ℤ)) + Phi ℤ n) := by
  have h1 := Phi_two_mul_add_one_eq_sq_add_int n
  have h2 := Phi_sq_sub_mul_U_two_mul_add_Phi_mul_sub_Phi_int n
  linear_combination h1 + h2

/-- Universal sandwich relation between `M_r(X)^2` and `Phi_r(X)` in `ℤ[X]`:
`X * (M_r(X)^2 - Phi_r(X)) = M_r(X)^2 - 1`. -/
theorem X_mul_M_sq_sub_Phi_int (r : ℕ) :
    X * (M ℤ r ^ 2 - Phi ℤ r) = M ℤ r ^ 2 - 1 := by
  have h1 := X_mul_Phi ℤ r
  have h2 := T_odd_sub_one_int r
  linear_combination -h1 - h2

/-- Universal sandwich relation between `Phi_r(X)` and `P_r(X)^2` in `ℤ[X]`:
`X * (Phi_r(X) - P_r(X)^2) = P_r(X)^2 - 1`. -/
theorem X_mul_Phi_sub_P_sq_int (r : ℕ) :
    X * (Phi ℤ r - P ℤ r ^ 2) = P ℤ r ^ 2 - 1 := by
  have h1 := X_mul_Phi ℤ r
  have h2 := T_odd_add_one_int r
  linear_combination h1 + h2

/-- Universal relation `(X - 1) * (M_r(X)^2 - Phi_r(X)) = Phi_r(X) - 1` in `ℤ[X]`. -/
theorem X_sub_one_mul_M_sq_sub_Phi_int (r : ℕ) :
    (X - 1) * (M ℤ r ^ 2 - Phi ℤ r) = Phi ℤ r - 1 := by
  have h := X_mul_M_sq_sub_Phi_int r
  linear_combination h

/-- Universal relation `(X + 1) * (Phi_r(X) - P_r(X)^2) = Phi_r(X) - 1` in `ℤ[X]`. -/
theorem X_add_one_mul_Phi_sub_P_sq_int (r : ℕ) :
    (X + 1) * (Phi ℤ r - P ℤ r ^ 2) = Phi ℤ r - 1 := by
  have h := X_mul_Phi_sub_P_sq_int r
  linear_combination h

/-- Product identity `(X^2 - 1) * (M_r(X)^2 - Phi_r(X)) * (Phi_r(X) - P_r(X)^2) = (Phi_r(X) - 1)^2`
in `ℤ[X]`. -/
theorem X_sq_sub_one_mul_M_sq_sub_Phi_mul_Phi_sub_P_sq_int (r : ℕ) :
    (X ^ 2 - 1) * (M ℤ r ^ 2 - Phi ℤ r) * (Phi ℤ r - P ℤ r ^ 2) = (Phi ℤ r - 1) ^ 2 := by
  have h1 := X_sub_one_mul_M_sq_sub_Phi_int r
  have h2 := X_add_one_mul_Phi_sub_P_sq_int r
  linear_combination (X + 1) * (Phi ℤ r - P ℤ r ^ 2) * h1 + (Phi ℤ r - 1) * h2

/-- Exact factorization of `M_{2n}(X)^2 - Phi_{2n}(X)` in `ℤ[X]`. -/
theorem M_two_mul_sq_sub_Phi_two_mul_int (n : ℕ) :
    M ℤ (2 * (n : ℤ)) ^ 2 - Phi ℤ (2 * n) =
      2 * (X + 1) * U ℤ (2 * (n : ℤ)) * (U ℤ (2 * (n : ℤ)) - Phi ℤ n) := by
  have hne : (X - 1 : ℤ[X]) ≠ 0 := by
    intro h
    have := congr_arg (fun p : ℤ[X] => p.eval 0) h
    simp at this
  apply mul_left_cancel₀ hne
  have h1 := X_sub_one_mul_M_sq_sub_Phi_int (2 * n)
  have h2 := Phi_two_mul_sub_one_int n
  push_cast at h1
  linear_combination h1 + h2

/-- Exact factorization of `Phi_{2n}(X) - P_{2n}(X)^2` in `ℤ[X]`. -/
theorem Phi_two_mul_sub_P_two_mul_sq_int (n : ℕ) :
    Phi ℤ (2 * n) - P ℤ (2 * (n : ℤ)) ^ 2 =
      2 * (X - 1) * U ℤ (2 * (n : ℤ)) * (U ℤ (2 * (n : ℤ)) - Phi ℤ n) := by
  have hne : (X + 1 : ℤ[X]) ≠ 0 := by
    intro h
    have := congr_arg (fun p : ℤ[X] => p.eval 0) h
    simp at this
  apply mul_left_cancel₀ hne
  have h1 := X_add_one_mul_Phi_sub_P_sq_int (2 * n)
  have h2 := Phi_two_mul_sub_one_int n
  push_cast at h1
  linear_combination h1 + h2

/-- Exact factorization of `M_{2n+1}(X)^2 - Phi_{2n+1}(X)` in `ℤ[X]`. -/
theorem M_two_mul_add_one_sq_sub_Phi_two_mul_add_one_int (n : ℕ) :
    M ℤ (2 * (n : ℤ) + 1) ^ 2 - Phi ℤ (2 * n + 1) =
      2 * (X + 1) * U ℤ (2 * (n : ℤ)) * (U ℤ (2 * (n : ℤ)) + Phi ℤ n) := by
  have hne : (X - 1 : ℤ[X]) ≠ 0 := by
    intro h
    have := congr_arg (fun p : ℤ[X] => p.eval 0) h
    simp at this
  apply mul_left_cancel₀ hne
  have h1 := X_sub_one_mul_M_sq_sub_Phi_int (2 * n + 1)
  have h2 := Phi_two_mul_add_one_sub_one_int n
  push_cast at h1
  linear_combination h1 + h2

/-- Exact factorization of `Phi_{2n+1}(X) - P_{2n+1}(X)^2` in `ℤ[X]`. -/
theorem Phi_two_mul_add_one_sub_P_two_mul_add_one_sq_int (n : ℕ) :
    Phi ℤ (2 * n + 1) - P ℤ (2 * (n : ℤ) + 1) ^ 2 =
      2 * (X - 1) * U ℤ (2 * (n : ℤ)) * (U ℤ (2 * (n : ℤ)) + Phi ℤ n) := by
  have hne : (X + 1 : ℤ[X]) ≠ 0 := by
    intro h
    have := congr_arg (fun p : ℤ[X] => p.eval 0) h
    simp at this
  apply mul_left_cancel₀ hne
  have h1 := X_add_one_mul_Phi_sub_P_sq_int (2 * n + 1)
  have h2 := Phi_two_mul_add_one_sub_one_int n
  push_cast at h1
  linear_combination h1 + h2

/-- Pointwise coprimality of `Phi_r(u)` and `M_r(u)` for all `r : ℕ` and `u : ℤ`. -/
theorem isCoprime_Phi_eval_M_eval (r : ℕ) (u : ℤ) :
    IsCoprime ((Phi ℤ r).eval u) ((M ℤ r).eval u) := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u) (X_mul_M_sq_sub_Phi_int r)
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at h
  refine ⟨u, -(u - 1) * (M ℤ r).eval u, ?_⟩
  linear_combination -h

/-- Pointwise coprimality of `Phi_r(u)` and `P_r(u)` for all `r : ℕ` and `u : ℤ`. -/
theorem isCoprime_Phi_eval_P_eval (r : ℕ) (u : ℤ) :
    IsCoprime ((Phi ℤ r).eval u) ((P ℤ r).eval u) := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u) (X_mul_Phi_sub_P_sq_int r)
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at h
  refine ⟨-u, (u + 1) * (P ℤ r).eval u, ?_⟩
  linear_combination -h

/-- Decomposition `M_r(X) = T_r(X) + (X + 1) * U_{r-1}(X)`. -/
theorem M_eq_T_add_X_add_one_mul_U (R : Type*) [CommRing R] (r : ℤ) :
    M R r = T R r + (X + 1) * U R (r - 1) := by
  dsimp [M]
  have h := T_eq_U_sub_X_mul_U R r
  linear_combination -h

/-- Decomposition `P_r(X) = T_r(X) + (X - 1) * U_{r-1}(X)`. -/
theorem P_eq_T_add_X_sub_one_mul_U (R : Type*) [CommRing R] (r : ℤ) :
    P R r = T R r + (X - 1) * U R (r - 1) := by
  dsimp [P]
  have h := T_eq_U_sub_X_mul_U R r
  linear_combination -h

/-- Universal polynomial Bezout identity `T_r(X) * M_r(X) - (X + 1) * U_{r-1}(X) * P_r(X) = 1`
in `ℤ[X]`. -/
theorem T_mul_M_sub_X_add_one_mul_U_mul_P_int (r : ℤ) :
    T ℤ r * M ℤ r - (X + 1) * U ℤ (r - 1) * P ℤ r = 1 := by
  have hM := M_eq_T_add_X_add_one_mul_U ℤ r
  have hP := P_eq_T_add_X_sub_one_mul_U ℤ r
  have hT := T_sq_sub_mul_U_sq_int r
  linear_combination T ℤ r * hM - (X + 1) * U ℤ (r - 1) * hP + hT

/-- Universal polynomial Bezout identity `T_r(X) * P_r(X) - (X - 1) * U_{r-1}(X) * M_r(X) = 1`
in `ℤ[X]`. -/
theorem T_mul_P_sub_X_sub_one_mul_U_mul_M_int (r : ℤ) :
    T ℤ r * P ℤ r - (X - 1) * U ℤ (r - 1) * M ℤ r = 1 := by
  have hM := M_eq_T_add_X_add_one_mul_U ℤ r
  have hP := P_eq_T_add_X_sub_one_mul_U ℤ r
  have hT := T_sq_sub_mul_U_sq_int r
  linear_combination -(X - 1) * U ℤ (r - 1) * hM + T ℤ r * hP + hT

/-- Universal quadratic identity `M_r(X)^2 - 2 * (X + 1) * U_r(X) * U_{r-1}(X) = 1` in `ℤ[X]`. -/
theorem M_sq_sub_two_mul_X_add_one_mul_U_mul_U_int (r : ℤ) :
    M ℤ r ^ 2 - 2 * (X + 1) * U ℤ r * U ℤ (r - 1) = 1 := by
  have h1 := T_mul_M_sub_X_add_one_mul_U_mul_P_int r
  have h2 := M_eq_T_add_X_add_one_mul_U ℤ r
  dsimp [M, P] at h1 h2 ⊢
  linear_combination h1 + (U ℤ r + U ℤ (r - 1)) * h2

/-- Universal quadratic identity `P_r(X)^2 - 2 * (X - 1) * U_r(X) * U_{r-1}(X) = 1` in `ℤ[X]`. -/
theorem P_sq_sub_two_mul_X_sub_one_mul_U_mul_U_int (r : ℤ) :
    P ℤ r ^ 2 - 2 * (X - 1) * U ℤ r * U ℤ (r - 1) = 1 := by
  have h1 := T_mul_P_sub_X_sub_one_mul_U_mul_M_int r
  have h2 := P_eq_T_add_X_sub_one_mul_U ℤ r
  dsimp [M, P] at h1 h2 ⊢
  linear_combination h1 + (U ℤ r - U ℤ (r - 1)) * h2

/-- Pointwise coprimality of `M_r(u)` and `P_r(u)` for all `r : ℤ` and `u : ℤ`. -/
theorem isCoprime_M_eval_P_eval (r u : ℤ) :
    IsCoprime ((M ℤ r).eval u) ((P ℤ r).eval u) := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u) (T_mul_M_sub_X_add_one_mul_U_mul_P_int r)
  simp only [eval_sub, eval_mul, eval_add, eval_X, eval_one] at h
  refine ⟨(T ℤ r).eval u, -(u + 1) * (U ℤ (r - 1)).eval u, ?_⟩
  linear_combination h

/-- Decomposition `M_r(X) = (X + 1) * U_r(X) - T_{r+1}(X)`. -/
theorem M_eq_X_add_one_mul_U_sub_T (R : Type*) [CommRing R] (r : ℤ) :
    M R r = (X + 1) * U R r - T R (r + 1) := by
  dsimp [M]
  have h := T_eq_X_mul_U_sub_U R (r - 1)
  rw [show r - 1 + 2 = r + 1 by ring, show r - 1 + 1 = r by ring] at h
  linear_combination h

/-- Decomposition `P_r(X) = T_{r+1}(X) - (X - 1) * U_r(X)`. -/
theorem P_eq_T_sub_X_sub_one_mul_U (R : Type*) [CommRing R] (r : ℤ) :
    P R r = T R (r + 1) - (X - 1) * U R r := by
  dsimp [P]
  have h := T_eq_X_mul_U_sub_U R (r - 1)
  rw [show r - 1 + 2 = r + 1 by ring, show r - 1 + 1 = r by ring] at h
  linear_combination -h

/-- Consecutive product identity `M_{r+1}(X) * M_r(X) + 1 = 2 * (X + 1) * U_r(X)^2` in `ℤ[X]`. -/
theorem M_add_one_mul_M_add_one_int (r : ℤ) :
    M ℤ (r + 1) * M ℤ r + 1 = 2 * (X + 1) * U ℤ r ^ 2 := by
  have h1 := M_eq_T_add_X_add_one_mul_U ℤ (r + 1)
  have h2 := M_eq_X_add_one_mul_U_sub_T ℤ r
  have h3 := T_sq_sub_mul_U_sq_int (r + 1)
  rw [show r + 1 - 1 = r by ring] at h1 h3
  linear_combination M ℤ r * h1 + (T ℤ (r + 1) + (X + 1) * U ℤ r) * h2 - h3

/-- Consecutive product identity `P_{r+1}(X) * P_r(X) - 1 = 2 * (X - 1) * U_r(X)^2` in `ℤ[X]`. -/
theorem P_add_one_mul_P_sub_one_int (r : ℤ) :
    P ℤ (r + 1) * P ℤ r - 1 = 2 * (X - 1) * U ℤ r ^ 2 := by
  have h1 := P_eq_T_add_X_sub_one_mul_U ℤ (r + 1)
  have h2 := P_eq_T_sub_X_sub_one_mul_U ℤ r
  have h3 := T_sq_sub_mul_U_sq_int (r + 1)
  rw [show r + 1 - 1 = r by ring] at h1 h3
  linear_combination P ℤ r * h1 + (T ℤ (r + 1) + (X - 1) * U ℤ r) * h2 + h3

/-- Wronskian identity `M_{r+1}(X) * P_r(X) - P_{r+1}(X) * M_r(X) = 2` in `ℤ[X]`. -/
theorem M_add_one_mul_P_sub_P_add_one_mul_M_int (r : ℤ) :
    M ℤ (r + 1) * P ℤ r - P ℤ (r + 1) * M ℤ r = 2 := by
  have h1 := M_eq_T_add_X_add_one_mul_U ℤ (r + 1)
  have h2 := M_eq_X_add_one_mul_U_sub_T ℤ r
  have h3 := P_eq_T_add_X_sub_one_mul_U ℤ (r + 1)
  have h4 := P_eq_T_sub_X_sub_one_mul_U ℤ r
  have h5 := T_sq_sub_mul_U_sq_int (r + 1)
  rw [show r + 1 - 1 = r by ring] at h1 h3 h5
  linear_combination P ℤ r * h1 - (T ℤ (r + 1) + (X - 1) * U ℤ r) * h2 - M ℤ r * h3 +
      (T ℤ (r + 1) + (X + 1) * U ℤ r) * h4 + 2 * h5

/-- Pointwise coprimality of `M_r(u)` and `U_r(u)` for all `r, u : ℤ`. -/
theorem isCoprime_M_eval_U_eval (r u : ℤ) :
    IsCoprime ((M ℤ r).eval u) ((U ℤ r).eval u) := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u) (M_sq_sub_two_mul_X_add_one_mul_U_mul_U_int r)
  simp only [eval_sub, eval_pow, eval_mul, eval_add, eval_X, eval_one, eval_ofNat] at h
  refine ⟨(M ℤ r).eval u, -2 * (u + 1) * (U ℤ (r - 1)).eval u, ?_⟩
  linear_combination h

/-- Pointwise coprimality of `M_r(u)` and `U_{r-1}(u)` for all `r, u : ℤ`. -/
theorem isCoprime_M_eval_U_sub_one_eval (r u : ℤ) :
    IsCoprime ((M ℤ r).eval u) ((U ℤ (r - 1)).eval u) := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u) (M_sq_sub_two_mul_X_add_one_mul_U_mul_U_int r)
  simp only [eval_sub, eval_pow, eval_mul, eval_add, eval_X, eval_one, eval_ofNat] at h
  refine ⟨(M ℤ r).eval u, -2 * (u + 1) * (U ℤ r).eval u, ?_⟩
  linear_combination h

/-- Pointwise coprimality of `P_r(u)` and `U_r(u)` for all `r, u : ℤ`. -/
theorem isCoprime_P_eval_U_eval (r u : ℤ) :
    IsCoprime ((P ℤ r).eval u) ((U ℤ r).eval u) := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u) (P_sq_sub_two_mul_X_sub_one_mul_U_mul_U_int r)
  simp only [eval_sub, eval_pow, eval_mul, eval_X, eval_one, eval_ofNat] at h
  refine ⟨(P ℤ r).eval u, -2 * (u - 1) * (U ℤ (r - 1)).eval u, ?_⟩
  linear_combination h

/-- Pointwise coprimality of `P_r(u)` and `U_{r-1}(u)` for all `r, u : ℤ`. -/
theorem isCoprime_P_eval_U_sub_one_eval (r u : ℤ) :
    IsCoprime ((P ℤ r).eval u) ((U ℤ (r - 1)).eval u) := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u) (P_sq_sub_two_mul_X_sub_one_mul_U_mul_U_int r)
  simp only [eval_sub, eval_pow, eval_mul, eval_X, eval_one, eval_ofNat] at h
  refine ⟨(P ℤ r).eval u, -2 * (u - 1) * (U ℤ r).eval u, ?_⟩
  linear_combination h

/-- Pointwise coprimality of consecutive `M_{r+1}(u)` and `M_r(u)` for all `r, u : ℤ`. -/
theorem isCoprime_M_add_one_eval_M_eval (r u : ℤ) :
    IsCoprime ((M ℤ (r + 1)).eval u) ((M ℤ r).eval u) := by
  have h1 := congr_arg (fun p : ℤ[X] => p.eval u) (M_add_one_mul_M_add_one_int r)
  have h2 := congr_arg (fun p : ℤ[X] => p.eval u) (M_eq_T_add_X_add_one_mul_U ℤ (r + 1))
  have h3 := congr_arg (fun p : ℤ[X] => p.eval u) (M_eq_X_add_one_mul_U_sub_T ℤ r)
  rw [show r + 1 - 1 = r by ring] at h2
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] at h1 h2 h3
  refine ⟨(U ℤ r).eval u, (U ℤ r).eval u - (M ℤ (r + 1)).eval u, ?_⟩
  linear_combination -h1 + (U ℤ r).eval u * (h2 + h3)

/-- Pointwise coprimality of consecutive `P_{r+1}(u)` and `P_r(u)` for all `r, u : ℤ`. -/
theorem isCoprime_P_add_one_eval_P_eval (r u : ℤ) :
    IsCoprime ((P ℤ (r + 1)).eval u) ((P ℤ r).eval u) := by
  have h1 := congr_arg (fun p : ℤ[X] => p.eval u) (P_add_one_mul_P_sub_one_int r)
  have h2 := congr_arg (fun p : ℤ[X] => p.eval u) (P_eq_T_add_X_sub_one_mul_U ℤ (r + 1))
  have h3 := congr_arg (fun p : ℤ[X] => p.eval u) (P_eq_T_sub_X_sub_one_mul_U ℤ r)
  rw [show r + 1 - 1 = r by ring] at h2
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] at h1 h2 h3
  refine ⟨(P ℤ r).eval u - (U ℤ r).eval u, (U ℤ r).eval u, ?_⟩
  linear_combination h1 - (U ℤ r).eval u * (h2 - h3)

/-- Halving factorization `M_{2r}(X) + 1 = 2 * T_r(X) * M_r(X)` in `ℤ[X]`. -/
theorem M_two_mul_add_one_int (r : ℤ) :
    M ℤ (2 * r) + 1 = 2 * T ℤ r * M ℤ r := by
  have hne : (X - 1 : ℤ[X]) ≠ 0 := by
    intro h
    have := congr_arg (fun p : ℤ[X] => p.eval 0) h
    simp at this
  apply mul_left_cancel₀ hne
  have h1 := X_sub_one_mul_M ℤ (2 * r)
  have h2 := X_sub_one_mul_M ℤ r
  have h3 := T_mul_T ℤ (r + 1) r
  have h4 := T_mul_T ℤ r r
  rw [show r + 1 + r = 2 * r + 1 by ring, show r + 1 - r = 1 by ring, T_one] at h3
  rw [show r + r = 2 * r by ring, sub_self, T_zero] at h4
  linear_combination h1 - 2 * T ℤ r * h2 - h3 + h4

/-- Halving factorization `M_{2r+1}(X) - 1 = 2 * T_{r+1}(X) * M_r(X)` in `ℤ[X]`. -/
theorem M_two_mul_add_one_sub_one_int (r : ℤ) :
    M ℤ (2 * r + 1) - 1 = 2 * T ℤ (r + 1) * M ℤ r := by
  have hne : (X - 1 : ℤ[X]) ≠ 0 := by
    intro h
    have := congr_arg (fun p : ℤ[X] => p.eval 0) h
    simp at this
  apply mul_left_cancel₀ hne
  have h1 := X_sub_one_mul_M ℤ (2 * r + 1)
  have h2 := X_sub_one_mul_M ℤ r
  have h3 := T_mul_T ℤ (r + 1) (r + 1)
  have h4 := T_mul_T ℤ (r + 1) r
  rw [show 2 * r + 1 + 1 = 2 * r + 2 by ring] at h1
  rw [show r + 1 + (r + 1) = 2 * r + 2 by ring, sub_self, T_zero] at h3
  rw [show r + 1 + r = 2 * r + 1 by ring, show r + 1 - r = 1 by ring, T_one] at h4
  linear_combination h1 - 2 * T ℤ (r + 1) * h2 - h3 + h4

/-- Halving factorization `P_{2r}(X) + 1 = 2 * T_r(X) * P_r(X)` in `ℤ[X]`. -/
theorem P_two_mul_add_one_int (r : ℤ) :
    P ℤ (2 * r) + 1 = 2 * T ℤ r * P ℤ r := by
  have hne : (X + 1 : ℤ[X]) ≠ 0 := by
    intro h
    have := congr_arg (fun p : ℤ[X] => p.eval 0) h
    simp at this
  apply mul_left_cancel₀ hne
  have h1 := X_add_one_mul_P ℤ (2 * r)
  have h2 := X_add_one_mul_P ℤ r
  have h3 := T_mul_T ℤ (r + 1) r
  have h4 := T_mul_T ℤ r r
  rw [show r + 1 + r = 2 * r + 1 by ring, show r + 1 - r = 1 by ring, T_one] at h3
  rw [show r + r = 2 * r by ring, sub_self, T_zero] at h4
  linear_combination h1 - 2 * T ℤ r * h2 - h3 - h4

/-- Halving factorization `P_{2r+1}(X) + 1 = 2 * T_{r+1}(X) * P_r(X)` in `ℤ[X]`. -/
theorem P_two_mul_add_one_add_one_int (r : ℤ) :
    P ℤ (2 * r + 1) + 1 = 2 * T ℤ (r + 1) * P ℤ r := by
  have hne : (X + 1 : ℤ[X]) ≠ 0 := by
    intro h
    have := congr_arg (fun p : ℤ[X] => p.eval 0) h
    simp at this
  apply mul_left_cancel₀ hne
  have h1 := X_add_one_mul_P ℤ (2 * r + 1)
  have h2 := X_add_one_mul_P ℤ r
  have h3 := T_mul_T ℤ (r + 1) (r + 1)
  have h4 := T_mul_T ℤ (r + 1) r
  rw [show 2 * r + 1 + 1 = 2 * r + 2 by ring] at h1
  rw [show r + 1 + (r + 1) = 2 * r + 2 by ring, sub_self, T_zero] at h3
  rw [show r + 1 + r = 2 * r + 1 by ring, show r + 1 - r = 1 by ring, T_one] at h4
  linear_combination h1 - 2 * T ℤ (r + 1) * h2 - h3 - h4

/-- Square-difference decomposition `M_{2r}(X) = M_r(X)^2 - 2 * (X + 1) * U_{r-1}(X)^2` in `ℤ[X]`. -/
theorem M_two_mul_eq_sq_sub_int (r : ℤ) :
    M ℤ (2 * r) = M ℤ r ^ 2 - 2 * (X + 1) * U ℤ (r - 1) ^ 2 := by
  have h1 := M_two_mul_add_one_int r
  have h2 := M_eq_T_add_X_add_one_mul_U ℤ r
  have h3 := M_sq_sub_two_mul_X_add_one_mul_U_mul_U_int r
  have h4 : M ℤ r = U ℤ r + U ℤ (r - 1) := rfl
  linear_combination h1 - 2 * M ℤ r * h2 + h3 - 2 * (X + 1) * U ℤ (r - 1) * h4

/-- Square-difference decomposition `M_{2r+1}(X) = 2 * (X + 1) * U_r(X)^2 - M_r(X)^2` in `ℤ[X]`. -/
theorem M_two_mul_add_one_eq_sub_sq_int (r : ℤ) :
    M ℤ (2 * r + 1) = 2 * (X + 1) * U ℤ r ^ 2 - M ℤ r ^ 2 := by
  have h1 := M_two_mul_add_one_sub_one_int r
  have h2 := M_eq_X_add_one_mul_U_sub_T ℤ r
  have h3 := M_sq_sub_two_mul_X_add_one_mul_U_mul_U_int r
  have h4 : M ℤ r = U ℤ r + U ℤ (r - 1) := rfl
  linear_combination h1 + 2 * M ℤ r * h2 - h3 + 2 * (X + 1) * U ℤ r * h4

/-- Square-sum decomposition `P_{2r}(X) = P_r(X)^2 + 2 * (X - 1) * U_{r-1}(X)^2` in `ℤ[X]`. -/
theorem P_two_mul_eq_sq_add_int (r : ℤ) :
    P ℤ (2 * r) = P ℤ r ^ 2 + 2 * (X - 1) * U ℤ (r - 1) ^ 2 := by
  have h1 := P_two_mul_add_one_int r
  have h2 := P_eq_T_add_X_sub_one_mul_U ℤ r
  have h3 := P_sq_sub_two_mul_X_sub_one_mul_U_mul_U_int r
  have h4 : P ℤ r = U ℤ r - U ℤ (r - 1) := rfl
  linear_combination h1 - 2 * P ℤ r * h2 + h3 - 2 * (X - 1) * U ℤ (r - 1) * h4

/-- Square-sum decomposition `P_{2r+1}(X) = P_r(X)^2 + 2 * (X - 1) * U_r(X)^2` in `ℤ[X]`. -/
theorem P_two_mul_add_one_eq_sq_add_int (r : ℤ) :
    P ℤ (2 * r + 1) = P ℤ r ^ 2 + 2 * (X - 1) * U ℤ r ^ 2 := by
  have h1 := P_two_mul_add_one_add_one_int r
  have h2 := P_eq_T_sub_X_sub_one_mul_U ℤ r
  have h3 := P_sq_sub_two_mul_X_sub_one_mul_U_mul_U_int r
  have h4 : P ℤ r = U ℤ r - U ℤ (r - 1) := rfl
  linear_combination h1 - 2 * P ℤ r * h2 + h3 + 2 * (X - 1) * U ℤ r * h4

/-- Halving factorization `M_{2r}(X) - 1 = 2 * (X + 1) * P_r(X) * U_{r-1}(X)` in `ℤ[X]`. -/
theorem M_two_mul_sub_one_int (r : ℤ) :
    M ℤ (2 * r) - 1 = 2 * (X + 1) * P ℤ r * U ℤ (r - 1) := by
  have h1 := M_two_mul_eq_sq_sub_int r
  have h2 := M_sq_sub_two_mul_X_add_one_mul_U_mul_U_int r
  have h3 : P ℤ r = U ℤ r - U ℤ (r - 1) := rfl
  linear_combination h1 + h2 - 2 * (X + 1) * U ℤ (r - 1) * h3

/-- Halving factorization `M_{2r+1}(X) + 1 = 2 * (X + 1) * P_r(X) * U_r(X)` in `ℤ[X]`. -/
theorem M_two_mul_add_one_add_one_int (r : ℤ) :
    M ℤ (2 * r + 1) + 1 = 2 * (X + 1) * P ℤ r * U ℤ r := by
  have h1 := M_two_mul_add_one_eq_sub_sq_int r
  have h2 := M_sq_sub_two_mul_X_add_one_mul_U_mul_U_int r
  have h3 : P ℤ r = U ℤ r - U ℤ (r - 1) := rfl
  linear_combination h1 - h2 - 2 * (X + 1) * U ℤ r * h3

/-- Halving factorization `P_{2r}(X) - 1 = 2 * (X - 1) * M_r(X) * U_{r-1}(X)` in `ℤ[X]`. -/
theorem P_two_mul_sub_one_int (r : ℤ) :
    P ℤ (2 * r) - 1 = 2 * (X - 1) * M ℤ r * U ℤ (r - 1) := by
  have h1 := P_two_mul_eq_sq_add_int r
  have h2 := P_sq_sub_two_mul_X_sub_one_mul_U_mul_U_int r
  have h3 : M ℤ r = U ℤ r + U ℤ (r - 1) := rfl
  linear_combination h1 + h2 - 2 * (X - 1) * U ℤ (r - 1) * h3

/-- Halving factorization `P_{2r+1}(X) - 1 = 2 * (X - 1) * M_r(X) * U_r(X)` in `ℤ[X]`. -/
theorem P_two_mul_add_one_sub_one_int (r : ℤ) :
    P ℤ (2 * r + 1) - 1 = 2 * (X - 1) * M ℤ r * U ℤ r := by
  have h1 := P_two_mul_add_one_eq_sq_add_int r
  have h2 := P_sq_sub_two_mul_X_sub_one_mul_U_mul_U_int r
  have h3 : M ℤ r = U ℤ r + U ℤ (r - 1) := rfl
  linear_combination h1 + h2 - 2 * (X - 1) * U ℤ r * h3

/-- Difference-of-squares identity `U_{2r}(X) = U_r(X)^2 - U_{r-1}(X)^2` in `ℤ[X]`. -/
theorem U_two_mul_eq_U_sq_sub_U_sq_int (r : ℤ) :
    U ℤ (2 * r) = U ℤ r ^ 2 - U ℤ (r - 1) ^ 2 := by
  have hne : (2 * (X ^ 2 - 1) : ℤ[X]) ≠ 0 := by
    intro h
    have := congr_arg (fun p : ℤ[X] => p.eval 0) h
    simp at this
  apply mul_left_cancel₀ hne
  have h1 := T_even_sub_one_int (r + 1)
  have h2 := T_even_sub_one_int r
  have hA := T_eq_X_mul_U_sub_U ℤ (2 * r)
  have hB := U_eq_X_mul_U_add_T ℤ (2 * r)
  have hC := T_eq_X_mul_U_sub_U ℤ (2 * r - 1)
  have hD := T_eq_U_sub_X_mul_U ℤ (2 * r)
  rw [show 2 * (r + 1) = 2 * r + 2 by ring, show r + 1 - 1 = r by ring] at h1
  rw [show 2 * r - 1 + 2 = 2 * r + 1 by ring, show 2 * r - 1 + 1 = 2 * r by ring] at hC
  linear_combination h1 - h2 - hA - X * hB - X * hC + hD

/-- Difference-of-squares identity `U_{2r}(X) = U_r(X)^2 - U_{r-1}(X)^2` over any commutative ring. -/
theorem U_two_mul_eq_U_sq_sub_U_sq (R : Type*) [CommRing R] (r : ℤ) :
    U R (2 * r) = U R r ^ 2 - U R (r - 1) ^ 2 := by
  have h := congr_arg (Polynomial.map (Int.castRingHom R)) (U_two_mul_eq_U_sq_sub_U_sq_int r)
  simpa using h

/-- Factorization `U_{2r}(X) = M_r(X) * P_r(X)` over any commutative ring. -/
theorem U_two_mul_eq_M_mul_P (R : Type*) [CommRing R] (r : ℤ) :
    U R (2 * r) = M R r * P R r := by
  dsimp [M, P]
  linear_combination U_two_mul_eq_U_sq_sub_U_sq R r

/-- Difference of squares `M_r(X)^2 - P_r(X)^2 = 4 * U_r(X) * U_{r-1}(X)` over any commutative ring. -/
theorem M_sq_sub_P_sq (R : Type*) [CommRing R] (r : ℤ) :
    M R r ^ 2 - P R r ^ 2 = 4 * U R r * U R (r - 1) := by
  dsimp [M, P]
  ring

/-- Universal factorization `X * (Phi_r(X) - 1) = 2 * (X^2 - 1) * U_r(X) * U_{r-1}(X)` in `ℤ[X]`. -/
theorem X_mul_Phi_sub_one_int (r : ℕ) :
    X * (Phi ℤ r - 1) = 2 * (X ^ 2 - 1) * U ℤ r * U ℤ (r - 1) := by
  have h1 := X_sub_one_mul_M_sq_sub_Phi_int r
  have h2 := X_mul_M_sq_sub_Phi_int r
  have h3 := M_sq_sub_two_mul_X_add_one_mul_U_mul_U_int r
  linear_combination -X * h1 + (X - 1) * h2 + (X - 1) * h3

/-- Universal relation `X * (U_{2r}(X) - Phi_r(X)) = U_{2r-1}(X)` in `ℤ[X]`. -/
theorem X_mul_U_two_mul_sub_Phi_int (r : ℕ) :
    X * (U ℤ (2 * (r : ℤ)) - Phi ℤ r) = U ℤ (2 * (r : ℤ) - 1) := by
  have h1 := X_mul_Phi ℤ r
  have h2 := T_eq_X_mul_U_sub_U ℤ (2 * (r : ℤ) - 1)
  rw [show 2 * (r : ℤ) - 1 + 2 = 2 * (r : ℤ) + 1 by ring,
      show 2 * (r : ℤ) - 1 + 1 = 2 * (r : ℤ) by ring] at h2
  linear_combination -h1 - h2

/-- Universal relation `X * (U_{2r}(X) + Phi_r(X)) = U_{2r+1}(X)` in `ℤ[X]`. -/
theorem X_mul_U_two_mul_add_Phi_int (r : ℕ) :
    X * (U ℤ (2 * (r : ℤ)) + Phi ℤ r) = U ℤ (2 * (r : ℤ) + 1) := by
  have h1 := X_mul_Phi ℤ r
  have h2 := U_eq_X_mul_U_add_T ℤ (2 * (r : ℤ))
  linear_combination h1 - h2

/-- Pointwise coprimality of `Phi_r(u)` and `U_{2r}(u)` for all `r : ℕ` and `u : ℤ`. -/
theorem isCoprime_Phi_eval_U_two_mul_eval (r : ℕ) (u : ℤ) :
    IsCoprime ((Phi ℤ r).eval u) ((U ℤ (2 * (r : ℤ))).eval u) := by
  rw [U_two_mul_eq_M_mul_P, eval_mul]
  exact (isCoprime_Phi_eval_M_eval r u).mul_right (isCoprime_Phi_eval_P_eval r u)

/-- Composition identity `Phi_n(X) = P_n(2 * X^2 - 1)` in `ℤ[X]`. -/
theorem Phi_eq_P_comp_two_mul_X_sq_sub_one_int (n : ℕ) :
    Phi ℤ n = (P ℤ n).comp (2 * X ^ 2 - 1) := by
  have hne : (2 * X ^ 2 : ℤ[X]) ≠ 0 := by
    intro h
    have := congr_arg (fun p : ℤ[X] => p.eval 1) h
    simp at this
  apply mul_left_cancel₀ hne
  have h1 := congr_arg (fun p : ℤ[X] => p.comp (2 * X ^ 2 - 1)) (X_add_one_mul_P ℤ n)
  simp only [mul_comp, add_comp, X_comp, one_comp] at h1
  have hT1 : (T ℤ ((n : ℤ) + 1)).comp (2 * X ^ 2 - 1) = T ℤ (2 * (n : ℤ) + 2) := by
    rw [← T_two ℤ, ← T_mul, show ((n : ℤ) + 1) * 2 = 2 * (n : ℤ) + 2 by ring]
  have hT0 : (T ℤ (n : ℤ)).comp (2 * X ^ 2 - 1) = T ℤ (2 * (n : ℤ)) := by
    rw [← T_two ℤ, ← T_mul, mul_comm]
  rw [hT1, hT0] at h1
  have h2 := T_add_two ℤ (2 * (n : ℤ))
  have h3 := X_mul_Phi ℤ n
  linear_combination 2 * X * h3 - h2 - h1

/-- Composition identity `U_{2r}(X) = M_r(2 * X^2 - 1)` in `ℤ[X]`. -/
theorem U_two_mul_eq_M_comp_two_mul_X_sq_sub_one_int (r : ℤ) :
    U ℤ (2 * r) = (M ℤ r).comp (2 * X ^ 2 - 1) := by
  have hne : (2 * (X ^ 2 - 1) : ℤ[X]) ≠ 0 := by
    intro h
    have := congr_arg (fun p : ℤ[X] => p.eval 0) h
    simp at this
  apply mul_left_cancel₀ hne
  have h1 := congr_arg (fun p : ℤ[X] => p.comp (2 * X ^ 2 - 1)) (X_sub_one_mul_M ℤ r)
  simp only [mul_comp, sub_comp, X_comp, one_comp] at h1
  have hT1 : (T ℤ (r + 1)).comp (2 * X ^ 2 - 1) = T ℤ (2 * r + 2) := by
    rw [← T_two ℤ, ← T_mul, show (r + 1) * 2 = 2 * r + 2 by ring]
  have hT0 : (T ℤ r).comp (2 * X ^ 2 - 1) = T ℤ (2 * r) := by
    rw [← T_two ℤ, ← T_mul, mul_comm]
  rw [hT1, hT0] at h1
  have hA := T_eq_X_mul_U_sub_U ℤ (2 * r)
  have hB := U_eq_X_mul_U_add_T ℤ (2 * r)
  have hC := T_eq_X_mul_U_sub_U ℤ (2 * r - 1)
  have hD := T_eq_U_sub_X_mul_U ℤ (2 * r)
  rw [show 2 * r - 1 + 2 = 2 * r + 1 by ring, show 2 * r - 1 + 1 = 2 * r by ring] at hC
  linear_combination -h1 - hA - X * hB - X * hC + hD

/-- Multiplicative quadratic composition identity `M_r(2 * X^2 - 1) = M_r(X) * P_r(X)` in `ℤ[X]`. -/
theorem M_comp_two_mul_X_sq_sub_one_eq_M_mul_P_int (r : ℤ) :
    (M ℤ r).comp (2 * X ^ 2 - 1) = M ℤ r * P ℤ r := by
  rw [← U_two_mul_eq_M_comp_two_mul_X_sq_sub_one_int, U_two_mul_eq_M_mul_P]

/-- Decomposition `U_{2n}(X) + Phi_n(X) = 2 * U_n(2 * X^2 - 1)` in `ℤ[X]`. -/
theorem U_two_mul_add_Phi_eq_two_mul_U_comp_int (n : ℕ) :
    U ℤ (2 * (n : ℤ)) + Phi ℤ n = 2 * (U ℤ n).comp (2 * X ^ 2 - 1) := by
  rw [U_two_mul_eq_M_comp_two_mul_X_sq_sub_one_int, Phi_eq_P_comp_two_mul_X_sq_sub_one_int]
  dsimp [M, P]
  simp only [add_comp, sub_comp]
  ring

/-- Decomposition `U_{2n}(X) - Phi_n(X) = 2 * U_{n-1}(2 * X^2 - 1)` in `ℤ[X]`. -/
theorem U_two_mul_sub_Phi_eq_two_mul_U_comp_int (n : ℕ) :
    U ℤ (2 * (n : ℤ)) - Phi ℤ n = 2 * (U ℤ ((n : ℤ) - 1)).comp (2 * X ^ 2 - 1) := by
  rw [U_two_mul_eq_M_comp_two_mul_X_sq_sub_one_int, Phi_eq_P_comp_two_mul_X_sq_sub_one_int]
  dsimp [M, P]
  simp only [add_comp, sub_comp]
  ring

/-- Denominator-free consecutive product identity
`Phi_{n+1}(X) * Phi_n(X) - 4 * (X^2 - 1) * U_n(2 * X^2 - 1)^2 = 1` in `ℤ[X]`. -/
theorem Phi_succ_mul_Phi_sub_four_mul_X_sq_sub_one_mul_U_comp_sq_int (n : ℕ) :
    Phi ℤ (n + 1) * Phi ℤ n - 4 * (X ^ 2 - 1) * (U ℤ n).comp (2 * X ^ 2 - 1) ^ 2 = 1 := by
  have h := congr_arg (fun p : ℤ[X] => p.comp (2 * X ^ 2 - 1))
    (P_add_one_mul_P_sub_one_int n)
  simp only [sub_comp, mul_comp, pow_comp, X_comp, one_comp, ofNat_comp] at h
  rw [Phi_eq_P_comp_two_mul_X_sq_sub_one_int (n + 1), Phi_eq_P_comp_two_mul_X_sq_sub_one_int n]
  push_cast
  linear_combination h

/-- Odd-index `U` composition identity `U_{2n+1}(X) = 2 * X * U_n(2 * X^2 - 1)` in `ℤ[X]`. -/
theorem U_two_mul_add_one_eq_two_mul_X_mul_U_comp_int (n : ℕ) :
    U ℤ (2 * (n : ℤ) + 1) = 2 * X * (U ℤ n).comp (2 * X ^ 2 - 1) := by
  have h1 := X_mul_U_two_mul_add_Phi_int n
  have h2 := U_two_mul_add_Phi_eq_two_mul_U_comp_int n
  linear_combination -h1 + X * h2

/-- Odd-index `U` composition identity `U_{2n-1}(X) = 2 * X * U_{n-1}(2 * X^2 - 1)` in `ℤ[X]`. -/
theorem U_two_mul_sub_one_eq_two_mul_X_mul_U_comp_int (n : ℕ) :
    U ℤ (2 * (n : ℤ) - 1) = 2 * X * (U ℤ ((n : ℤ) - 1)).comp (2 * X ^ 2 - 1) := by
  have h1 := X_mul_U_two_mul_sub_Phi_int n
  have h2 := U_two_mul_sub_Phi_eq_two_mul_U_comp_int n
  linear_combination -h1 + X * h2

/-- Universal Wronskian identity
`M_{n+1}(X) * P_{n+1}(X) * Phi_n(X) - M_n(X) * P_n(X) * Phi_{n+1}(X) = 2` in `ℤ[X]`. -/
theorem M_add_one_mul_P_mul_Phi_sub_M_mul_P_mul_Phi_succ_int (n : ℕ) :
    M ℤ ((n : ℤ) + 1) * P ℤ ((n : ℤ) + 1) * Phi ℤ n -
      M ℤ n * P ℤ n * Phi ℤ (n + 1) = 2 := by
  have h := congr_arg (fun p : ℤ[X] => p.comp (2 * X ^ 2 - 1))
    (M_add_one_mul_P_sub_P_add_one_mul_M_int n)
  simp only [sub_comp, mul_comp, ofNat_comp] at h
  rw [M_comp_two_mul_X_sq_sub_one_eq_M_mul_P_int ((n : ℤ) + 1),
      M_comp_two_mul_X_sq_sub_one_eq_M_mul_P_int n,
      ← Phi_eq_P_comp_two_mul_X_sq_sub_one_int n] at h
  have hP1 := Phi_eq_P_comp_two_mul_X_sq_sub_one_int (n + 1)
  push_cast at hP1
  rw [← hP1] at h
  linear_combination h

/-- Decomposition `Phi_n(X) = T_{2n}(X) + 2 * (X^2 - 1) * U_{n-1}(2 * X^2 - 1)` in `ℤ[X]`. -/
theorem Phi_eq_T_two_mul_add_two_mul_X_sq_sub_one_mul_U_comp_int (n : ℕ) :
    Phi ℤ n = T ℤ (2 * (n : ℤ)) + 2 * (X ^ 2 - 1) * (U ℤ ((n : ℤ) - 1)).comp (2 * X ^ 2 - 1) := by
  have h := congr_arg (fun p : ℤ[X] => p.comp (2 * X ^ 2 - 1))
    (P_eq_T_add_X_sub_one_mul_U ℤ n)
  simp only [add_comp, mul_comp, sub_comp, X_comp, one_comp] at h
  have hT0 : (T ℤ (n : ℤ)).comp (2 * X ^ 2 - 1) = T ℤ (2 * (n : ℤ)) := by
    rw [← T_two ℤ, ← T_mul, mul_comm]
  rw [hT0, ← Phi_eq_P_comp_two_mul_X_sq_sub_one_int n] at h
  linear_combination h

/-- Universal Bezout identity
`T_{2n}(X) * Phi_n(X) - 2 * (X^2 - 1) * U_{n-1}(2 * X^2 - 1) * M_n(X) * P_n(X) = 1` in `ℤ[X]`. -/
theorem T_two_mul_mul_Phi_sub_two_mul_X_sq_sub_one_mul_U_comp_mul_M_mul_P_int (n : ℕ) :
    T ℤ (2 * (n : ℤ)) * Phi ℤ n -
      2 * (X ^ 2 - 1) * (U ℤ ((n : ℤ) - 1)).comp (2 * X ^ 2 - 1) * M ℤ n * P ℤ n = 1 := by
  have h := congr_arg (fun p : ℤ[X] => p.comp (2 * X ^ 2 - 1))
    (T_mul_P_sub_X_sub_one_mul_U_mul_M_int n)
  simp only [sub_comp, mul_comp, X_comp, one_comp] at h
  have hT0 : (T ℤ (n : ℤ)).comp (2 * X ^ 2 - 1) = T ℤ (2 * (n : ℤ)) := by
    rw [← T_two ℤ, ← T_mul, mul_comm]
  rw [hT0, ← Phi_eq_P_comp_two_mul_X_sq_sub_one_int n,
      M_comp_two_mul_X_sq_sub_one_eq_M_mul_P_int n] at h
  linear_combination h

/-- Clean Bezout identity `T_{2n}(X) * (Phi_n(X) + M_n(X) * P_n(X)) - M_n(X) * P_n(X) * Phi_n(X) = 1`
in `ℤ[X]`. -/
theorem T_two_mul_mul_Phi_add_M_mul_P_sub_M_mul_P_mul_Phi_int (n : ℕ) :
    T ℤ (2 * (n : ℤ)) * (Phi ℤ n + M ℤ n * P ℤ n) - M ℤ n * P ℤ n * Phi ℤ n = 1 := by
  have h1 := T_two_mul_mul_Phi_sub_two_mul_X_sq_sub_one_mul_U_comp_mul_M_mul_P_int n
  have h2 := Phi_eq_T_two_mul_add_two_mul_X_sq_sub_one_mul_U_comp_int n
  linear_combination h1 - M ℤ n * P ℤ n * h2

/-- Pointwise coprimality of `T_{2n}(u)` and `Phi_n(u)` for all `n : ℕ` and `u : ℤ`. -/
theorem isCoprime_T_two_mul_eval_Phi_eval (n : ℕ) (u : ℤ) :
    IsCoprime ((T ℤ (2 * (n : ℤ))).eval u) ((Phi ℤ n).eval u) := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u)
    (T_two_mul_mul_Phi_add_M_mul_P_sub_M_mul_P_mul_Phi_int n)
  simp only [eval_sub, eval_add, eval_mul, eval_one] at h
  refine ⟨(Phi ℤ n).eval u + (M ℤ n).eval u * (P ℤ n).eval u,
    -(M ℤ n).eval u * (P ℤ n).eval u, ?_⟩
  linear_combination h

/-- Pointwise coprimality of `Phi_n(u)` and `U_n(2 * u^2 - 1)` for all `n : ℕ` and `u : ℤ`. -/
theorem isCoprime_Phi_eval_U_comp_eval (n : ℕ) (u : ℤ) :
    IsCoprime ((Phi ℤ n).eval u) ((U ℤ n).eval (2 * u ^ 2 - 1)) := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u) (Phi_eq_P_comp_two_mul_X_sq_sub_one_int n)
  simp only [eval_comp, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] at h
  rw [h]
  exact isCoprime_P_eval_U_eval n (2 * u ^ 2 - 1)

/-- Universal polynomial Bezout identity `(X + 1) * U_r(X) * P_r(X) - T_{r+1}(X) * M_r(X) = 1`
in `ℤ[X]`. -/
theorem X_add_one_mul_U_mul_P_sub_T_add_one_mul_M_int (r : ℤ) :
    (X + 1) * U ℤ r * P ℤ r - T ℤ (r + 1) * M ℤ r = 1 := by
  have hM := M_eq_X_add_one_mul_U_sub_T ℤ r
  have hP := P_eq_T_sub_X_sub_one_mul_U ℤ r
  have hT := T_sq_sub_mul_U_sq_int (r + 1)
  rw [show r + 1 - 1 = r by ring] at hT
  linear_combination (X + 1) * U ℤ r * hP - T ℤ (r + 1) * hM + hT

/-- Universal polynomial Bezout identity `T_{r+1}(X) * P_r(X) - (X - 1) * U_r(X) * M_r(X) = 1`
in `ℤ[X]`. -/
theorem T_add_one_mul_P_sub_X_sub_one_mul_U_mul_M_int (r : ℤ) :
    T ℤ (r + 1) * P ℤ r - (X - 1) * U ℤ r * M ℤ r = 1 := by
  have hM := M_eq_X_add_one_mul_U_sub_T ℤ r
  have hP := P_eq_T_sub_X_sub_one_mul_U ℤ r
  have hT := T_sq_sub_mul_U_sq_int (r + 1)
  rw [show r + 1 - 1 = r by ring] at hT
  linear_combination T ℤ (r + 1) * hP - (X - 1) * U ℤ r * hM + hT

/-- Pointwise coprimality of `T_{r+1}(u)` and `M_r(u)` for all `r, u : ℤ`. -/
theorem isCoprime_T_add_one_eval_M_eval (r u : ℤ) :
    IsCoprime ((T ℤ (r + 1)).eval u) ((M ℤ r).eval u) := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u) (T_add_one_mul_P_sub_X_sub_one_mul_U_mul_M_int r)
  simp only [eval_sub, eval_mul, eval_X, eval_one] at h
  refine ⟨(P ℤ r).eval u, -(u - 1) * (U ℤ r).eval u, ?_⟩
  linear_combination h

/-- Pointwise coprimality of `T_{r+1}(u)` and `P_r(u)` for all `r, u : ℤ`. -/
theorem isCoprime_T_add_one_eval_P_eval (r u : ℤ) :
    IsCoprime ((T ℤ (r + 1)).eval u) ((P ℤ r).eval u) := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u) (X_add_one_mul_U_mul_P_sub_T_add_one_mul_M_int r)
  simp only [eval_sub, eval_mul, eval_add, eval_X, eval_one] at h
  refine ⟨-(M ℤ r).eval u, (u + 1) * (U ℤ r).eval u, ?_⟩
  linear_combination h

/-- Decomposition `Phi_n(X) = T_{2n+2}(X) - 2 * (X^2 - 1) * U_n(2 * X^2 - 1)` in `ℤ[X]`. -/
theorem Phi_eq_T_two_mul_add_two_sub_two_mul_X_sq_sub_one_mul_U_comp_int (n : ℕ) :
    Phi ℤ n = T ℤ (2 * (n : ℤ) + 2) - 2 * (X ^ 2 - 1) * (U ℤ n).comp (2 * X ^ 2 - 1) := by
  have h := congr_arg (fun p : ℤ[X] => p.comp (2 * X ^ 2 - 1))
    (P_eq_T_sub_X_sub_one_mul_U ℤ n)
  simp only [sub_comp, mul_comp, X_comp, one_comp] at h
  have hT1 : (T ℤ ((n : ℤ) + 1)).comp (2 * X ^ 2 - 1) = T ℤ (2 * (n : ℤ) + 2) := by
    rw [← T_two ℤ, ← T_mul, show ((n : ℤ) + 1) * 2 = 2 * (n : ℤ) + 2 by ring]
  rw [hT1, ← Phi_eq_P_comp_two_mul_X_sq_sub_one_int n] at h
  linear_combination h

/-- Universal Bezout identity
`T_{2n+2}(X) * Phi_n(X) - 2 * (X^2 - 1) * U_n(2 * X^2 - 1) * M_n(X) * P_n(X) = 1` in `ℤ[X]`. -/
theorem T_two_mul_add_two_mul_Phi_sub_two_mul_X_sq_sub_one_mul_U_comp_mul_M_mul_P_int (n : ℕ) :
    T ℤ (2 * (n : ℤ) + 2) * Phi ℤ n -
      2 * (X ^ 2 - 1) * (U ℤ n).comp (2 * X ^ 2 - 1) * M ℤ n * P ℤ n = 1 := by
  have h := congr_arg (fun p : ℤ[X] => p.comp (2 * X ^ 2 - 1))
    (T_add_one_mul_P_sub_X_sub_one_mul_U_mul_M_int n)
  simp only [sub_comp, mul_comp, X_comp, one_comp] at h
  have hT1 : (T ℤ ((n : ℤ) + 1)).comp (2 * X ^ 2 - 1) = T ℤ (2 * (n : ℤ) + 2) := by
    rw [← T_two ℤ, ← T_mul, show ((n : ℤ) + 1) * 2 = 2 * (n : ℤ) + 2 by ring]
  rw [hT1, ← Phi_eq_P_comp_two_mul_X_sq_sub_one_int n,
      M_comp_two_mul_X_sq_sub_one_eq_M_mul_P_int n] at h
  linear_combination h

/-- Clean Bezout identity
`M_n(X) * P_n(X) * Phi_n(X) + T_{2n+2}(X) * (Phi_n(X) - M_n(X) * P_n(X)) = 1` in `ℤ[X]`. -/
theorem M_mul_P_mul_Phi_add_T_two_mul_add_two_mul_Phi_sub_M_mul_P_int (n : ℕ) :
    M ℤ n * P ℤ n * Phi ℤ n + T ℤ (2 * (n : ℤ) + 2) * (Phi ℤ n - M ℤ n * P ℤ n) = 1 := by
  have h1 := T_two_mul_add_two_mul_Phi_sub_two_mul_X_sq_sub_one_mul_U_comp_mul_M_mul_P_int n
  have h2 := Phi_eq_T_two_mul_add_two_sub_two_mul_X_sq_sub_one_mul_U_comp_int n
  linear_combination h1 + M ℤ n * P ℤ n * h2

/-- Pointwise coprimality of `T_{2n+2}(u)` and `Phi_n(u)` for all `n : ℕ` and `u : ℤ`. -/
theorem isCoprime_T_two_mul_add_two_eval_Phi_eval (n : ℕ) (u : ℤ) :
    IsCoprime ((T ℤ (2 * (n : ℤ) + 2)).eval u) ((Phi ℤ n).eval u) := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u)
    (M_mul_P_mul_Phi_add_T_two_mul_add_two_mul_Phi_sub_M_mul_P_int n)
  simp only [eval_add, eval_sub, eval_mul, eval_one] at h
  refine ⟨(Phi ℤ n).eval u - (M ℤ n).eval u * (P ℤ n).eval u,
    (M ℤ n).eval u * (P ℤ n).eval u, ?_⟩
  linear_combination h

/-- Factorization `T_{4r+2}(X) - 1 = 2 * (X^2 - 1) * M_r(X)^2 * P_r(X)^2` in `ℤ[X]`. -/
theorem T_four_mul_add_two_sub_one_int (r : ℕ) :
    T ℤ (4 * (r : ℤ) + 2) - 1 = 2 * (X ^ 2 - 1) * M ℤ r ^ 2 * P ℤ r ^ 2 := by
  have h1 := T_even_sub_one_int (2 * (r : ℤ) + 1)
  have h2 := U_two_mul_eq_M_mul_P ℤ r
  rw [show 2 * (2 * (r : ℤ) + 1) = 4 * (r : ℤ) + 2 by ring,
      show 2 * (r : ℤ) + 1 - 1 = 2 * (r : ℤ) by ring, h2] at h1
  linear_combination h1

/-- Factorization `T_{4r+2}(X) + 1 = 2 * X^2 * Phi_r(X)^2` in `ℤ[X]`. -/
theorem T_four_mul_add_two_add_one_int (r : ℕ) :
    T ℤ (4 * (r : ℤ) + 2) + 1 = 2 * X ^ 2 * Phi ℤ r ^ 2 := by
  have h1 := T_mul_T ℤ (2 * (r : ℤ) + 1) (2 * (r : ℤ) + 1)
  have h2 := X_mul_Phi ℤ r
  rw [show 2 * (r : ℤ) + 1 + (2 * (r : ℤ) + 1) = 4 * (r : ℤ) + 2 by ring,
      sub_self, T_zero] at h1
  linear_combination -h1 - 2 * (X * Phi ℤ r + T ℤ (2 * (r : ℤ) + 1)) * h2

/-- Composition factorization `T_{4r+2}(X) = (2 * X^2 - 1) * Phi_r(2 * X^2 - 1)` in `ℤ[X]`. -/
theorem T_four_mul_add_two_eq_mul_Phi_comp_int (r : ℕ) :
    T ℤ (4 * (r : ℤ) + 2) = (2 * X ^ 2 - 1) * (Phi ℤ r).comp (2 * X ^ 2 - 1) := by
  have h1 := congr_arg (fun p : ℤ[X] => p.comp (2 * X ^ 2 - 1)) (X_mul_Phi ℤ r)
  simp only [mul_comp, X_comp] at h1
  have hT : (T ℤ (2 * (r : ℤ) + 1)).comp (2 * X ^ 2 - 1) = T ℤ (4 * (r : ℤ) + 2) := by
    rw [← T_two ℤ, ← T_mul, show (2 * (r : ℤ) + 1) * 2 = 4 * (r : ℤ) + 2 by ring]
  rw [hT] at h1
  exact h1.symm

/-- Universal divisibility identity
`(2 * X^2 - 1) * (Phi_r(2 * X^2 - 1) - Phi_r(X)^2) = Phi_r(X)^2 - 1` in `ℤ[X]`. -/
theorem two_mul_X_sq_sub_one_mul_Phi_comp_sub_Phi_sq_int (r : ℕ) :
    (2 * X ^ 2 - 1) * ((Phi ℤ r).comp (2 * X ^ 2 - 1) - Phi ℤ r ^ 2) = Phi ℤ r ^ 2 - 1 := by
  have h1 := T_four_mul_add_two_add_one_int r
  have h2 := T_four_mul_add_two_eq_mul_Phi_comp_int r
  linear_combination h1 - h2

/-- Universal divisibility identity
`(2 * X^2 - 1) * (M_r(X)^2 * P_r(X)^2 - Phi_r(2 * X^2 - 1)) = M_r(X)^2 * P_r(X)^2 - 1` in `ℤ[X]`. -/
theorem two_mul_X_sq_sub_one_mul_M_sq_mul_P_sq_sub_Phi_comp_int (r : ℕ) :
    (2 * X ^ 2 - 1) * (M ℤ r ^ 2 * P ℤ r ^ 2 - (Phi ℤ r).comp (2 * X ^ 2 - 1)) =
      M ℤ r ^ 2 * P ℤ r ^ 2 - 1 := by
  have h1 := T_four_mul_add_two_sub_one_int r
  have h2 := T_four_mul_add_two_eq_mul_Phi_comp_int r
  linear_combination -h1 + h2

/-- Clean square-sum decomposition
`Phi_{2n}(X) = Phi_n(X)^2 + 4 * (X^2 - 1) * U_{n-1}(2 * X^2 - 1)^2` in `ℤ[X]`. -/
theorem Phi_two_mul_eq_sq_add_four_mul_int (n : ℕ) :
    Phi ℤ (2 * n) = Phi ℤ n ^ 2 + 4 * (X ^ 2 - 1) * (U ℤ ((n : ℤ) - 1)).comp (2 * X ^ 2 - 1) ^ 2 := by
  have h1 := Phi_two_mul_eq_sq_add_int n
  have h2 := U_two_mul_sub_Phi_eq_two_mul_U_comp_int n
  rw [h2] at h1
  linear_combination h1

/-- Clean square-sum decomposition
`Phi_{2n+1}(X) = Phi_n(X)^2 + 4 * (X^2 - 1) * U_n(2 * X^2 - 1)^2` in `ℤ[X]`. -/
theorem Phi_two_mul_add_one_eq_sq_add_four_mul_int (n : ℕ) :
    Phi ℤ (2 * n + 1) = Phi ℤ n ^ 2 + 4 * (X ^ 2 - 1) * (U ℤ n).comp (2 * X ^ 2 - 1) ^ 2 := by
  have h1 := Phi_two_mul_add_one_eq_sq_add_int n
  have h2 := U_two_mul_add_Phi_eq_two_mul_U_comp_int n
  rw [h2] at h1
  linear_combination h1

/-- Clean halving factorization
`Phi_{2n}(X) - 1 = 4 * (X^2 - 1) * M_n(X) * P_n(X) * U_{n-1}(2 * X^2 - 1)` in `ℤ[X]`. -/
theorem Phi_two_mul_sub_one_eq_four_mul_int (n : ℕ) :
    Phi ℤ (2 * n) - 1 =
      4 * (X ^ 2 - 1) * M ℤ n * P ℤ n * (U ℤ ((n : ℤ) - 1)).comp (2 * X ^ 2 - 1) := by
  have h1 := Phi_two_mul_sub_one_int n
  have h2 := U_two_mul_eq_M_mul_P ℤ n
  have h3 := U_two_mul_sub_Phi_eq_two_mul_U_comp_int n
  rw [h3, h2] at h1
  linear_combination h1

/-- Clean halving factorization
`Phi_{2n+1}(X) - 1 = 4 * (X^2 - 1) * M_n(X) * P_n(X) * U_n(2 * X^2 - 1)` in `ℤ[X]`. -/
theorem Phi_two_mul_add_one_sub_one_eq_four_mul_int (n : ℕ) :
    Phi ℤ (2 * n + 1) - 1 =
      4 * (X ^ 2 - 1) * M ℤ n * P ℤ n * (U ℤ n).comp (2 * X ^ 2 - 1) := by
  have h1 := Phi_two_mul_add_one_sub_one_int n
  have h2 := U_two_mul_eq_M_mul_P ℤ n
  have h3 := U_two_mul_add_Phi_eq_two_mul_U_comp_int n
  rw [h3, h2] at h1
  linear_combination h1

/-- Clean quadratic identity
`Phi_n(X)^2 - 4 * (X^2 - 1) * U_n(2 * X^2 - 1) * U_{n-1}(2 * X^2 - 1) = 1` in `ℤ[X]`. -/
theorem Phi_sq_sub_four_mul_X_sq_sub_one_mul_U_comp_mul_U_comp_int (n : ℕ) :
    Phi ℤ n ^ 2 -
      4 * (X ^ 2 - 1) * (U ℤ n).comp (2 * X ^ 2 - 1) * (U ℤ ((n : ℤ) - 1)).comp (2 * X ^ 2 - 1) = 1 := by
  have h := congr_arg (fun p : ℤ[X] => p.comp (2 * X ^ 2 - 1))
    (P_sq_sub_two_mul_X_sub_one_mul_U_mul_U_int n)
  simp only [sub_comp, pow_comp, mul_comp, X_comp, one_comp, ofNat_comp] at h
  rw [Phi_eq_P_comp_two_mul_X_sq_sub_one_int n]
  linear_combination h

/-- Odd-index Chebyshev composition law for `Phi`:
`Phi_{2sr+s+r}(X) = Phi_r(X) * Phi_s(T_{2r+1}(X))` in `ℤ[X]`. -/
theorem Phi_comp_T_odd_int (s r : ℕ) :
    Phi ℤ (2 * s * r + s + r) = Phi ℤ r * (Phi ℤ s).comp (T ℤ (2 * (r : ℤ) + 1)) := by
  have hne : (X : ℤ[X]) ≠ 0 := X_ne_zero
  apply mul_left_cancel₀ hne
  have h1 := X_mul_Phi ℤ (2 * s * r + s + r)
  have h2 := X_mul_Phi ℤ r
  have h3 := congr_arg (fun p : ℤ[X] => p.comp (T ℤ (2 * (r : ℤ) + 1))) (X_mul_Phi ℤ s)
  simp only [mul_comp, X_comp] at h3
  rw [← T_mul] at h3
  push_cast at h1
  rw [show (2 * (s : ℤ) + 1) * (2 * (r : ℤ) + 1) =
      2 * (2 * (s : ℤ) * (r : ℤ) + (s : ℤ) + (r : ℤ)) + 1 by ring] at h3
  linear_combination h1 - (Phi ℤ s).comp (T ℤ (2 * (r : ℤ) + 1)) * h2 - h3

/-- Tripling factorization `M_{3r+1}(X) = M_r(X) * (2 * T_{2r+1}(X) + 1)` in `ℤ[X]`. -/
theorem M_three_mul_add_one_int (r : ℤ) :
    M ℤ (3 * r + 1) = M ℤ r * (2 * T ℤ (2 * r + 1) + 1) := by
  have hne : (X - 1 : ℤ[X]) ≠ 0 := by
    intro h
    have := congr_arg (fun p : ℤ[X] => p.eval 0) h
    simp at this
  apply mul_left_cancel₀ hne
  have h1 := X_sub_one_mul_M ℤ (3 * r + 1)
  have h2 := X_sub_one_mul_M ℤ r
  have h3 := T_mul_T ℤ (2 * r + 1) (r + 1)
  have h4 := T_mul_T ℤ (2 * r + 1) r
  rw [show 3 * r + 1 + 1 = 3 * r + 2 by ring] at h1
  rw [show 2 * r + 1 + (r + 1) = 3 * r + 2 by ring,
      show 2 * r + 1 - (r + 1) = r by ring] at h3
  rw [show 2 * r + 1 + r = 3 * r + 1 by ring,
      show 2 * r + 1 - r = r + 1 by ring] at h4
  linear_combination h1 - (2 * T ℤ (2 * r + 1) + 1) * h2 - h3 + h4

/-- Tripling factorization `P_{3r+1}(X) = P_r(X) * (2 * T_{2r+1}(X) - 1)` in `ℤ[X]`. -/
theorem P_three_mul_add_one_int (r : ℤ) :
    P ℤ (3 * r + 1) = P ℤ r * (2 * T ℤ (2 * r + 1) - 1) := by
  have hne : (X + 1 : ℤ[X]) ≠ 0 := by
    intro h
    have := congr_arg (fun p : ℤ[X] => p.eval 0) h
    simp at this
  apply mul_left_cancel₀ hne
  have h1 := X_add_one_mul_P ℤ (3 * r + 1)
  have h2 := X_add_one_mul_P ℤ r
  have h3 := T_mul_T ℤ (2 * r + 1) (r + 1)
  have h4 := T_mul_T ℤ (2 * r + 1) r
  rw [show 3 * r + 1 + 1 = 3 * r + 2 by ring] at h1
  rw [show 2 * r + 1 + (r + 1) = 3 * r + 2 by ring,
      show 2 * r + 1 - (r + 1) = r by ring] at h3
  rw [show 2 * r + 1 + r = 3 * r + 1 by ring,
      show 2 * r + 1 - r = r + 1 by ring] at h4
  linear_combination h1 - (2 * T ℤ (2 * r + 1) - 1) * h2 - h3 - h4

/-- Odd-index Chebyshev squared composition law for `M`:
`M_{2sr+s+r}(X)^2 = M_r(X)^2 * M_s(T_{2r+1}(X))^2` in `ℤ[X]`. -/
theorem M_comp_T_odd_sq_int (s r : ℤ) :
    M ℤ (2 * s * r + s + r) ^ 2 = M ℤ r ^ 2 * (M ℤ s).comp (T ℤ (2 * r + 1)) ^ 2 := by
  have hne : (X - 1 : ℤ[X]) ≠ 0 := by
    intro h
    have := congr_arg (fun p : ℤ[X] => p.eval 0) h
    simp at this
  apply mul_left_cancel₀ hne
  have h1 := T_odd_sub_one_int (2 * s * r + s + r)
  have h2 := T_odd_sub_one_int r
  have h3 := congr_arg (fun p : ℤ[X] => p.comp (T ℤ (2 * r + 1))) (T_odd_sub_one_int s)
  simp only [sub_comp, one_comp, mul_comp, X_comp, pow_comp] at h3
  rw [← T_mul, show (2 * s + 1) * (2 * r + 1) = 2 * (2 * s * r + s + r) + 1 by ring] at h3
  linear_combination -h1 + (M ℤ s).comp (T ℤ (2 * r + 1)) ^ 2 * h2 + h3

/-- Odd-index Chebyshev squared composition law for `P`:
`P_{2sr+s+r}(X)^2 = P_r(X)^2 * P_s(T_{2r+1}(X))^2` in `ℤ[X]`. -/
theorem P_comp_T_odd_sq_int (s r : ℤ) :
    P ℤ (2 * s * r + s + r) ^ 2 = P ℤ r ^ 2 * (P ℤ s).comp (T ℤ (2 * r + 1)) ^ 2 := by
  have hne : (X + 1 : ℤ[X]) ≠ 0 := by
    intro h
    have := congr_arg (fun p : ℤ[X] => p.eval 0) h
    simp at this
  apply mul_left_cancel₀ hne
  have h1 := T_odd_add_one_int (2 * s * r + s + r)
  have h2 := T_odd_add_one_int r
  have h3 := congr_arg (fun p : ℤ[X] => p.comp (T ℤ (2 * r + 1))) (T_odd_add_one_int s)
  simp only [add_comp, one_comp, mul_comp, X_comp, pow_comp] at h3
  rw [← T_mul, show (2 * s + 1) * (2 * r + 1) = 2 * (2 * s * r + s + r) + 1 by ring] at h3
  linear_combination -h1 + (P ℤ s).comp (T ℤ (2 * r + 1)) ^ 2 * h2 + h3

theorem P_eval_one (R : Type*) [CommRing R] (r : ℤ) :
    (P R r).eval 1 = 1 := by
  simp [P, U_eval_one]

theorem M_eval_neg_one (R : Type*) [CommRing R] (r : ℤ) :
    (M R r).eval (-1) = r.negOnePow := by
  simp only [M, eval_add, U_eval_neg_one, Int.negOnePow_sub, Int.negOnePow_one]
  push_cast
  ring

/-- Odd-index Chebyshev composition law for `M`:
`M_{2sr+s+r}(X) = M_r(X) * M_s(T_{2r+1}(X))` in `ℤ[X]`. -/
theorem M_comp_T_odd_int (s r : ℤ) :
    M ℤ (2 * s * r + s + r) = M ℤ r * (M ℤ s).comp (T ℤ (2 * r + 1)) := by
  have hsq : M ℤ (2 * s * r + s + r) ^ 2 = (M ℤ r * (M ℤ s).comp (T ℤ (2 * r + 1))) ^ 2 := by
    linear_combination M_comp_T_odd_sq_int s r
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso
    have hev := congr_arg (fun p : ℤ[X] => p.eval 1) h
    simp only [eval_neg, eval_mul, eval_comp, T_eval_one, M_eval_one] at hev
    push_cast at hev
    have hmul : 2 * (2 * s + 1) * (2 * r + 1) = 0 := by linear_combination hev
    rcases mul_eq_zero.mp hmul with h1 | hr
    · rcases mul_eq_zero.mp h1 with h2 | hs <;> omega
    · omega

/-- Odd-index Chebyshev composition law for `P`:
`P_{2sr+s+r}(X) = P_r(X) * P_s(T_{2r+1}(X))` in `ℤ[X]`. -/
theorem P_comp_T_odd_int (s r : ℤ) :
    P ℤ (2 * s * r + s + r) = P ℤ r * (P ℤ s).comp (T ℤ (2 * r + 1)) := by
  have hsq : P ℤ (2 * s * r + s + r) ^ 2 = (P ℤ r * (P ℤ s).comp (T ℤ (2 * r + 1))) ^ 2 := by
    linear_combination P_comp_T_odd_sq_int s r
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso
    have hev := congr_arg (fun p : ℤ[X] => p.eval 1) h
    simp only [eval_neg, eval_mul, eval_comp, T_eval_one, P_eval_one] at hev
    omega

/-- Odd-index Chebyshev commutation law for `Phi`:
`Phi_r(X) * Phi_s(T_{2r+1}(X)) = Phi_s(X) * Phi_r(T_{2s+1}(X))` in `ℤ[X]`. -/
theorem Phi_comp_T_odd_comm_int (s r : ℕ) :
    Phi ℤ r * (Phi ℤ s).comp (T ℤ (2 * (r : ℤ) + 1)) =
      Phi ℤ s * (Phi ℤ r).comp (T ℤ (2 * (s : ℤ) + 1)) := by
  rw [← Phi_comp_T_odd_int s r, ← Phi_comp_T_odd_int r s,
      show 2 * s * r + s + r = 2 * r * s + r + s by ring]

/-- Odd-index Chebyshev commutation law for `M`:
`M_r(X) * M_s(T_{2r+1}(X)) = M_s(X) * M_r(T_{2s+1}(X))` in `ℤ[X]`. -/
theorem M_comp_T_odd_comm_int (s r : ℤ) :
    M ℤ r * (M ℤ s).comp (T ℤ (2 * r + 1)) =
      M ℤ s * (M ℤ r).comp (T ℤ (2 * s + 1)) := by
  rw [← M_comp_T_odd_int s r, ← M_comp_T_odd_int r s,
      show 2 * s * r + s + r = 2 * r * s + r + s by ring]

/-- Odd-index Chebyshev commutation law for `P`:
`P_r(X) * P_s(T_{2r+1}(X)) = P_s(X) * P_r(T_{2s+1}(X))` in `ℤ[X]`. -/
theorem P_comp_T_odd_comm_int (s r : ℤ) :
    P ℤ r * (P ℤ s).comp (T ℤ (2 * r + 1)) =
      P ℤ s * (P ℤ r).comp (T ℤ (2 * s + 1)) := by
  rw [← P_comp_T_odd_int s r, ← P_comp_T_odd_int r s,
      show 2 * s * r + s + r = 2 * r * s + r + s by ring]

/-- Even-index `U` composition law under odd-index `T`:
`U_{2*(2sr+s+r)}(X) = U_{2r}(X) * U_{2s}(T_{2r+1}(X))` in `ℤ[X]`. -/
theorem U_two_mul_comp_T_odd_int (s r : ℤ) :
    U ℤ (2 * (2 * s * r + s + r)) = U ℤ (2 * r) * (U ℤ (2 * s)).comp (T ℤ (2 * r + 1)) := by
  rw [U_two_mul_eq_M_mul_P ℤ (2 * s * r + s + r),
      U_two_mul_eq_M_mul_P ℤ r,
      U_two_mul_eq_M_mul_P ℤ s,
      mul_comp, M_comp_T_odd_int s r, P_comp_T_odd_int s r]
  ring

/-- Any common divisor of `Phi_r(u)` and `Phi_s(T_{2r+1}(u))` divides `2s + 1`. -/
theorem dvd_two_mul_add_one_of_dvd_Phi_eval_and_dvd_Phi_comp_T_odd_eval {s r : ℕ} {u d : ℤ}
    (hd1 : d ∣ (Phi ℤ r).eval u)
    (hd2 : d ∣ (Phi ℤ s).eval ((T ℤ (2 * (r : ℤ) + 1)).eval u)) :
    d ∣ 2 * (s : ℤ) + 1 := by
  have hdT : d ∣ (T ℤ (2 * (r : ℤ) + 1)).eval u := by
    rw [T_odd_eval_eq_mul_Phi_eval]
    exact dvd_mul_of_dvd_right hd1 u
  exact dvd_two_mul_add_one_of_dvd_Phi_eval hdT hd2

/-- Any common divisor of `M_r(u)` and `M_s(T_{2r+1}(u))` divides `2s + 1`. -/
theorem dvd_two_mul_add_one_of_dvd_M_eval_and_dvd_M_comp_T_odd_eval {s r u d : ℤ}
    (hd1 : d ∣ (M ℤ r).eval u)
    (hd2 : d ∣ (M ℤ s).eval ((T ℤ (2 * r + 1)).eval u)) :
    d ∣ 2 * s + 1 := by
  have hdT : d ∣ (T ℤ (2 * r + 1)).eval u - 1 := by
    rw [T_odd_eval_sub_one]
    exact dvd_mul_of_dvd_right (dvd_pow hd1 (by decide : 2 ≠ 0)) (u - 1)
  exact dvd_two_mul_add_one_of_dvd_M_eval hdT hd2

/-- Any common divisor of `P_r(u)` and `P_s(T_{2r+1}(u))` divides `2s + 1`. -/
theorem dvd_two_mul_add_one_of_dvd_P_eval_and_dvd_P_comp_T_odd_eval {s r u d : ℤ}
    (hd1 : d ∣ (P ℤ r).eval u)
    (hd2 : d ∣ (P ℤ s).eval ((T ℤ (2 * r + 1)).eval u)) :
    d ∣ 2 * s + 1 := by
  have hdT : d ∣ (T ℤ (2 * r + 1)).eval u + 1 := by
    rw [T_odd_eval_add_one]
    exact dvd_mul_of_dvd_right (dvd_pow hd1 (by decide : 2 ≠ 0)) (u + 1)
  exact dvd_two_mul_add_one_of_dvd_P_eval hdT hd2

/-- If a prime `p` divides `Phi_r(u)`, does not divide `2s + 1`, and `p^2 ∣ Phi_{2sr+s+r}(u)`,
then `p^2 ∣ Phi_r(u)`. -/
theorem sq_dvd_Phi_eval_of_sq_dvd_Phi_comp_T_odd_eval {p s r : ℕ} (hp : p.Prime) {u : ℤ}
    (hpPhi : (p : ℤ) ∣ (Phi ℤ r).eval u)
    (hndvd : ¬ (p : ℤ) ∣ 2 * (s : ℤ) + 1)
    (hsq : (p : ℤ) ^ 2 ∣ (Phi ℤ (2 * s * r + s + r)).eval u) :
    (p : ℤ) ^ 2 ∣ (Phi ℤ r).eval u := by
  have hcomp := congr_arg (fun q : ℤ[X] => q.eval u) (Phi_comp_T_odd_int s r)
  simp only [eval_mul, eval_comp] at hcomp
  rw [hcomp] at hsq
  have hnot : ¬ (p : ℤ) ∣ (Phi ℤ s).eval ((T ℤ (2 * (r : ℤ) + 1)).eval u) :=
    fun h => hndvd (dvd_two_mul_add_one_of_dvd_Phi_eval_and_dvd_Phi_comp_T_odd_eval hpPhi h)
  have hcop : IsCoprime ((p : ℤ) ^ 2) ((Phi ℤ s).eval ((T ℤ (2 * (r : ℤ) + 1)).eval u)) :=
    (isCoprime_prime_of_not_dvd hp hnot).pow_left
  exact hcop.dvd_of_dvd_mul_right hsq

/-- If a prime `p` divides `Phi_s(T_{2r+1}(u))`, does not divide `2s + 1`, and
`p^2 ∣ Phi_{2sr+s+r}(u)`, then `p^2 ∣ Phi_s(T_{2r+1}(u))`. -/
theorem sq_dvd_Phi_comp_T_odd_eval_of_sq_dvd_Phi_comp_T_odd_eval {p s r : ℕ} (hp : p.Prime) {u : ℤ}
    (hpPhi : (p : ℤ) ∣ (Phi ℤ s).eval ((T ℤ (2 * (r : ℤ) + 1)).eval u))
    (hndvd : ¬ (p : ℤ) ∣ 2 * (s : ℤ) + 1)
    (hsq : (p : ℤ) ^ 2 ∣ (Phi ℤ (2 * s * r + s + r)).eval u) :
    (p : ℤ) ^ 2 ∣ (Phi ℤ s).eval ((T ℤ (2 * (r : ℤ) + 1)).eval u) := by
  have hcomp := congr_arg (fun q : ℤ[X] => q.eval u) (Phi_comp_T_odd_int s r)
  simp only [eval_mul, eval_comp] at hcomp
  rw [hcomp] at hsq
  have hnot : ¬ (p : ℤ) ∣ (Phi ℤ r).eval u :=
    fun h => hndvd (dvd_two_mul_add_one_of_dvd_Phi_eval_and_dvd_Phi_comp_T_odd_eval h hpPhi)
  have hcop : IsCoprime ((p : ℤ) ^ 2) ((Phi ℤ r).eval u) :=
    (isCoprime_prime_of_not_dvd hp hnot).pow_left
  exact hcop.dvd_of_dvd_mul_left hsq

/-- Euclidean shift identity `M_{2s+1+c}(X) - M_c(X) = 2 * T_{s+c+1}(X) * M_s(X)` in `ℤ[X]`. -/
theorem M_two_mul_add_one_add_sub_M_int (s c : ℤ) :
    M ℤ (2 * s + 1 + c) - M ℤ c = 2 * T ℤ (s + c + 1) * M ℤ s := by
  have hne : (X - 1 : ℤ[X]) ≠ 0 := by
    intro h
    have := congr_arg (fun p : ℤ[X] => p.eval 0) h
    simp at this
  apply mul_left_cancel₀ hne
  have h1 := X_sub_one_mul_M ℤ (2 * s + 1 + c)
  have h2 := X_sub_one_mul_M ℤ c
  have h3 := X_sub_one_mul_M ℤ s
  have h4 := T_mul_T ℤ (s + c + 1) (s + 1)
  have h5 := T_mul_T ℤ (s + c + 1) s
  rw [show 2 * s + 1 + c + 1 = 2 * s + c + 2 by ring] at h1
  rw [show s + c + 1 + (s + 1) = 2 * s + c + 2 by ring,
      show s + c + 1 - (s + 1) = c by ring] at h4
  rw [show s + c + 1 + s = 2 * s + 1 + c by ring,
      show s + c + 1 - s = c + 1 by ring] at h5
  linear_combination h1 - h2 - 2 * T ℤ (s + c + 1) * h3 - h4 + h5

/-- Euclidean reflection identity `M_{2s-c}(X) + M_c(X) = 2 * T_{s-c}(X) * M_s(X)` in `ℤ[X]`. -/
theorem M_two_mul_sub_add_M_int (s c : ℤ) :
    M ℤ (2 * s - c) + M ℤ c = 2 * T ℤ (s - c) * M ℤ s := by
  have hne : (X - 1 : ℤ[X]) ≠ 0 := by
    intro h
    have := congr_arg (fun p : ℤ[X] => p.eval 0) h
    simp at this
  apply mul_left_cancel₀ hne
  have h1 := X_sub_one_mul_M ℤ (2 * s - c)
  have h2 := X_sub_one_mul_M ℤ c
  have h3 := X_sub_one_mul_M ℤ s
  have h4 := T_mul_T ℤ (s + 1) (s - c)
  have h5 := T_mul_T ℤ s (s - c)
  rw [show s + 1 + (s - c) = 2 * s - c + 1 by ring,
      show s + 1 - (s - c) = c + 1 by ring] at h4
  rw [show s + (s - c) = 2 * s - c by ring,
      show s - (s - c) = c by ring] at h5
  linear_combination h1 + h2 - 2 * T ℤ (s - c) * h3 - h4 + h5

/-- Euclidean shift identity `P_{2s+1+c}(X) + P_c(X) = 2 * T_{s+c+1}(X) * P_s(X)` in `ℤ[X]`. -/
theorem P_two_mul_add_one_add_add_P_int (s c : ℤ) :
    P ℤ (2 * s + 1 + c) + P ℤ c = 2 * T ℤ (s + c + 1) * P ℤ s := by
  have hne : (X + 1 : ℤ[X]) ≠ 0 := by
    intro h
    have := congr_arg (fun p : ℤ[X] => p.eval 0) h
    simp at this
  apply mul_left_cancel₀ hne
  have h1 := X_add_one_mul_P ℤ (2 * s + 1 + c)
  have h2 := X_add_one_mul_P ℤ c
  have h3 := X_add_one_mul_P ℤ s
  have h4 := T_mul_T ℤ (s + c + 1) (s + 1)
  have h5 := T_mul_T ℤ (s + c + 1) s
  rw [show 2 * s + 1 + c + 1 = 2 * s + c + 2 by ring] at h1
  rw [show s + c + 1 + (s + 1) = 2 * s + c + 2 by ring,
      show s + c + 1 - (s + 1) = c by ring] at h4
  rw [show s + c + 1 + s = 2 * s + 1 + c by ring,
      show s + c + 1 - s = c + 1 by ring] at h5
  linear_combination h1 + h2 - 2 * T ℤ (s + c + 1) * h3 - h4 - h5

/-- Euclidean reflection identity `P_{2s-c}(X) + P_c(X) = 2 * T_{s-c}(X) * P_s(X)` in `ℤ[X]`. -/
theorem P_two_mul_sub_add_P_int (s c : ℤ) :
    P ℤ (2 * s - c) + P ℤ c = 2 * T ℤ (s - c) * P ℤ s := by
  have hne : (X + 1 : ℤ[X]) ≠ 0 := by
    intro h
    have := congr_arg (fun p : ℤ[X] => p.eval 0) h
    simp at this
  apply mul_left_cancel₀ hne
  have h1 := X_add_one_mul_P ℤ (2 * s - c)
  have h2 := X_add_one_mul_P ℤ c
  have h3 := X_add_one_mul_P ℤ s
  have h4 := T_mul_T ℤ (s + 1) (s - c)
  have h5 := T_mul_T ℤ s (s - c)
  rw [show s + 1 + (s - c) = 2 * s - c + 1 by ring,
      show s + 1 - (s - c) = c + 1 by ring] at h4
  rw [show s + (s - c) = 2 * s - c by ring,
      show s - (s - c) = c by ring] at h5
  linear_combination h1 + h2 - 2 * T ℤ (s - c) * h3 - h4 - h5

/-- Euclidean shift identity `Phi_{2s+1+c}(X) + Phi_c(X) = 2 * T_{2*(s+c+1)}(X) * Phi_s(X)` in `ℤ[X]`. -/
theorem Phi_two_mul_add_one_add_add_Phi_int (s c : ℕ) :
    Phi ℤ (2 * s + 1 + c) + Phi ℤ c = 2 * T ℤ (2 * ((s : ℤ) + (c : ℤ) + 1)) * Phi ℤ s := by
  have h := congr_arg (fun p : ℤ[X] => p.comp (2 * X ^ 2 - 1))
    (P_two_mul_add_one_add_add_P_int s c)
  simp only [add_comp, mul_comp, ofNat_comp] at h
  have hT : (T ℤ ((s : ℤ) + (c : ℤ) + 1)).comp (2 * X ^ 2 - 1) =
      T ℤ (2 * ((s : ℤ) + (c : ℤ) + 1)) := by
    rw [← T_two ℤ, ← T_mul, mul_comm]
  have hP1 := Phi_eq_P_comp_two_mul_X_sq_sub_one_int (2 * s + 1 + c)
  push_cast at hP1
  rw [hT, ← hP1, ← Phi_eq_P_comp_two_mul_X_sq_sub_one_int c,
      ← Phi_eq_P_comp_two_mul_X_sq_sub_one_int s] at h
  exact h

/-- Symmetric Chebyshev step `M_{r+s}(X) + M_{r-s}(X) = 2 * T_s(X) * M_r(X)` in `ℤ[X]`. -/
theorem M_add_add_M_sub_int (r s : ℤ) :
    M ℤ (r + s) + M ℤ (r - s) = 2 * T ℤ s * M ℤ r := by
  have h := M_two_mul_sub_add_M_int r (r - s)
  rw [show 2 * r - (r - s) = r + s by ring, show r - (r - s) = s by ring] at h
  exact h

/-- Symmetric Chebyshev step `P_{r+s}(X) + P_{r-s}(X) = 2 * T_s(X) * P_r(X)` in `ℤ[X]`. -/
theorem P_add_add_P_sub_int (r s : ℤ) :
    P ℤ (r + s) + P ℤ (r - s) = 2 * T ℤ s * P ℤ r := by
  have h := P_two_mul_sub_add_P_int r (r - s)
  rw [show 2 * r - (r - s) = r + s by ring, show r - (r - s) = s by ring] at h
  exact h

theorem isCoprime_M_two_mul_add_one_add_eval_iff (s c u : ℤ) :
    IsCoprime ((M ℤ (2 * s + 1 + c)).eval u) ((M ℤ s).eval u) ↔
      IsCoprime ((M ℤ c).eval u) ((M ℤ s).eval u) := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u) (M_two_mul_add_one_add_sub_M_int s c)
  simp only [eval_sub, eval_mul, eval_ofNat] at h
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨a, b + 2 * a * (T ℤ (s + c + 1)).eval u, ?_⟩
    linear_combination hab - a * h
  · rintro ⟨a, b, hab⟩
    refine ⟨a, b - 2 * a * (T ℤ (s + c + 1)).eval u, ?_⟩
    linear_combination hab + a * h

theorem isCoprime_M_two_mul_sub_eval_iff (s c u : ℤ) :
    IsCoprime ((M ℤ (2 * s - c)).eval u) ((M ℤ s).eval u) ↔
      IsCoprime ((M ℤ c).eval u) ((M ℤ s).eval u) := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u) (M_two_mul_sub_add_M_int s c)
  simp only [eval_add, eval_mul, eval_ofNat] at h
  constructor <;>
  · rintro ⟨a, b, hab⟩
    refine ⟨-a, b + 2 * a * (T ℤ (s - c)).eval u, ?_⟩
    linear_combination hab - a * h

theorem isCoprime_P_two_mul_add_one_add_eval_iff (s c u : ℤ) :
    IsCoprime ((P ℤ (2 * s + 1 + c)).eval u) ((P ℤ s).eval u) ↔
      IsCoprime ((P ℤ c).eval u) ((P ℤ s).eval u) := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u) (P_two_mul_add_one_add_add_P_int s c)
  simp only [eval_add, eval_mul, eval_ofNat] at h
  constructor <;>
  · rintro ⟨a, b, hab⟩
    refine ⟨-a, b + 2 * a * (T ℤ (s + c + 1)).eval u, ?_⟩
    linear_combination hab - a * h

theorem isCoprime_P_two_mul_sub_eval_iff (s c u : ℤ) :
    IsCoprime ((P ℤ (2 * s - c)).eval u) ((P ℤ s).eval u) ↔
      IsCoprime ((P ℤ c).eval u) ((P ℤ s).eval u) := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u) (P_two_mul_sub_add_P_int s c)
  simp only [eval_add, eval_mul, eval_ofNat] at h
  constructor <;>
  · rintro ⟨a, b, hab⟩
    refine ⟨-a, b + 2 * a * (T ℤ (s - c)).eval u, ?_⟩
    linear_combination hab - a * h

/-- For any `a, s : ℕ` with `2a + 1` and `2s + 1` coprime, `M_a(u)` and `M_s(u)` are coprime
for all `u : ℤ`. -/
theorem isCoprime_M_eval_of_isCoprime_odd :
    ∀ a s : ℕ, IsCoprime (2 * (a : ℤ) + 1) (2 * (s : ℤ) + 1) → ∀ u : ℤ,
      IsCoprime ((M ℤ a).eval u) ((M ℤ s).eval u)
  | a, s, hcop, u => by
    rcases lt_trichotomy a s with hlt | rfl | hgt
    · exact (isCoprime_M_eval_of_isCoprime_odd s a hcop.symm u).symm
    · rcases hcop with ⟨k, l, hkl⟩
      have hdvd : 2 * (a : ℤ) + 1 ∣ 1 := ⟨k + l, by linear_combination -hkl⟩
      have hle := Int.le_of_dvd (by decide) hdvd
      have ha0 : a = 0 := by omega
      subst ha0
      simp [M, isCoprime_one_left]
    · by_cases hle : 2 * s + 1 ≤ a
      · let c := a - (2 * s + 1)
        have ha : (a : ℤ) = 2 * (s : ℤ) + 1 + (c : ℤ) := by omega
        have hcop_c : IsCoprime (2 * (c : ℤ) + 1) (2 * (s : ℤ) + 1) := by
          rcases hcop with ⟨k, l, hkl⟩
          refine ⟨k, 2 * k + l, ?_⟩
          linear_combination hkl - 2 * k * ha
        have hlt_c : c < a := by omega
        rw [ha, isCoprime_M_two_mul_add_one_add_eval_iff]
        exact isCoprime_M_eval_of_isCoprime_odd c s hcop_c u
      · let c := 2 * s - a
        have ha : (a : ℤ) = 2 * (s : ℤ) - (c : ℤ) := by omega
        have hcop_c : IsCoprime (2 * (c : ℤ) + 1) (2 * (s : ℤ) + 1) := by
          rcases hcop with ⟨k, l, hkl⟩
          refine ⟨-k, 2 * k + l, ?_⟩
          linear_combination hkl - 2 * k * ha
        have hlt_c : c < a := by omega
        rw [ha, isCoprime_M_two_mul_sub_eval_iff]
        exact isCoprime_M_eval_of_isCoprime_odd c s hcop_c u
  termination_by a s => 3 * a + 4 * s
  decreasing_by all_goals omega

/-- For any `a, s : ℕ` with `2a + 1` and `2s + 1` coprime, `P_a(u)` and `P_s(u)` are coprime
for all `u : ℤ`. -/
theorem isCoprime_P_eval_of_isCoprime_odd :
    ∀ a s : ℕ, IsCoprime (2 * (a : ℤ) + 1) (2 * (s : ℤ) + 1) → ∀ u : ℤ,
      IsCoprime ((P ℤ a).eval u) ((P ℤ s).eval u)
  | a, s, hcop, u => by
    rcases lt_trichotomy a s with hlt | rfl | hgt
    · exact (isCoprime_P_eval_of_isCoprime_odd s a hcop.symm u).symm
    · rcases hcop with ⟨k, l, hkl⟩
      have hdvd : 2 * (a : ℤ) + 1 ∣ 1 := ⟨k + l, by linear_combination -hkl⟩
      have hle := Int.le_of_dvd (by decide) hdvd
      have ha0 : a = 0 := by omega
      subst ha0
      simp [P, isCoprime_one_left]
    · by_cases hle : 2 * s + 1 ≤ a
      · let c := a - (2 * s + 1)
        have ha : (a : ℤ) = 2 * (s : ℤ) + 1 + (c : ℤ) := by omega
        have hcop_c : IsCoprime (2 * (c : ℤ) + 1) (2 * (s : ℤ) + 1) := by
          rcases hcop with ⟨k, l, hkl⟩
          refine ⟨k, 2 * k + l, ?_⟩
          linear_combination hkl - 2 * k * ha
        have hlt_c : c < a := by omega
        rw [ha, isCoprime_P_two_mul_add_one_add_eval_iff]
        exact isCoprime_P_eval_of_isCoprime_odd c s hcop_c u
      · let c := 2 * s - a
        have ha : (a : ℤ) = 2 * (s : ℤ) - (c : ℤ) := by omega
        have hcop_c : IsCoprime (2 * (c : ℤ) + 1) (2 * (s : ℤ) + 1) := by
          rcases hcop with ⟨k, l, hkl⟩
          refine ⟨-k, 2 * k + l, ?_⟩
          linear_combination hkl - 2 * k * ha
        have hlt_c : c < a := by omega
        rw [ha, isCoprime_P_two_mul_sub_eval_iff]
        exact isCoprime_P_eval_of_isCoprime_odd c s hcop_c u
  termination_by a s => 3 * a + 4 * s
  decreasing_by all_goals omega

/-- For any `a, s : ℕ` with `2a + 1` and `2s + 1` coprime, `Phi_a(u)` and `Phi_s(u)` are coprime
for all `u : ℤ`. -/
theorem isCoprime_Phi_eval_of_isCoprime_odd (a s : ℕ)
    (hcop : IsCoprime (2 * (a : ℤ) + 1) (2 * (s : ℤ) + 1)) (u : ℤ) :
    IsCoprime ((Phi ℤ a).eval u) ((Phi ℤ s).eval u) := by
  have ha := congr_arg (fun p : ℤ[X] => p.eval u) (Phi_eq_P_comp_two_mul_X_sq_sub_one_int a)
  have hs := congr_arg (fun p : ℤ[X] => p.eval u) (Phi_eq_P_comp_two_mul_X_sq_sub_one_int s)
  simp only [eval_comp, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] at ha hs
  rw [ha, hs]
  exact isCoprime_P_eval_of_isCoprime_odd a s hcop (2 * u ^ 2 - 1)

/-- If `2r + 1` and `2s + 1` are coprime, then `Phi_r(u) ∣ Phi_r(T_{2s+1}(u))` for all `u : ℤ`. -/
theorem Phi_eval_dvd_Phi_comp_T_odd_eval_of_isCoprime_odd (r s : ℕ)
    (hcop : IsCoprime (2 * (r : ℤ) + 1) (2 * (s : ℤ) + 1)) (u : ℤ) :
    (Phi ℤ r).eval u ∣ (Phi ℤ r).eval ((T ℤ (2 * (s : ℤ) + 1)).eval u) := by
  have hcomm := congr_arg (fun p : ℤ[X] => p.eval u) (Phi_comp_T_odd_comm_int s r)
  simp only [eval_mul, eval_comp] at hcomm
  have hdvd : (Phi ℤ r).eval u ∣
      (Phi ℤ s).eval u * (Phi ℤ r).eval ((T ℤ (2 * (s : ℤ) + 1)).eval u) :=
    ⟨(Phi ℤ s).eval ((T ℤ (2 * (r : ℤ) + 1)).eval u), hcomm.symm⟩
  exact (isCoprime_Phi_eval_of_isCoprime_odd r s hcop u).dvd_of_dvd_mul_left hdvd

/-- If `2r + 1` and `2s + 1` are coprime, then `M_r(u) ∣ M_r(T_{2s+1}(u))` for all `u : ℤ`. -/
theorem M_eval_dvd_M_comp_T_odd_eval_of_isCoprime_odd (r s : ℕ)
    (hcop : IsCoprime (2 * (r : ℤ) + 1) (2 * (s : ℤ) + 1)) (u : ℤ) :
    (M ℤ r).eval u ∣ (M ℤ r).eval ((T ℤ (2 * (s : ℤ) + 1)).eval u) := by
  have hcomm := congr_arg (fun p : ℤ[X] => p.eval u) (M_comp_T_odd_comm_int s r)
  simp only [eval_mul, eval_comp] at hcomm
  have hdvd : (M ℤ r).eval u ∣
      (M ℤ s).eval u * (M ℤ r).eval ((T ℤ (2 * (s : ℤ) + 1)).eval u) :=
    ⟨(M ℤ s).eval ((T ℤ (2 * (r : ℤ) + 1)).eval u), hcomm.symm⟩
  exact (isCoprime_M_eval_of_isCoprime_odd r s hcop u).dvd_of_dvd_mul_left hdvd

/-- If `2r + 1` and `2s + 1` are coprime, then `P_r(u) ∣ P_r(T_{2s+1}(u))` for all `u : ℤ`. -/
theorem P_eval_dvd_P_comp_T_odd_eval_of_isCoprime_odd (r s : ℕ)
    (hcop : IsCoprime (2 * (r : ℤ) + 1) (2 * (s : ℤ) + 1)) (u : ℤ) :
    (P ℤ r).eval u ∣ (P ℤ r).eval ((T ℤ (2 * (s : ℤ) + 1)).eval u) := by
  have hcomm := congr_arg (fun p : ℤ[X] => p.eval u) (P_comp_T_odd_comm_int s r)
  simp only [eval_mul, eval_comp] at hcomm
  have hdvd : (P ℤ r).eval u ∣
      (P ℤ s).eval u * (P ℤ r).eval ((T ℤ (2 * (s : ℤ) + 1)).eval u) :=
    ⟨(P ℤ s).eval ((T ℤ (2 * (r : ℤ) + 1)).eval u), hcomm.symm⟩
  exact (isCoprime_P_eval_of_isCoprime_odd r s hcop u).dvd_of_dvd_mul_left hdvd

/-- If `2r + 1` and `2s + 1` are coprime, then `Phi_r(u) * Phi_s(u) ∣ Phi_{2sr+s+r}(u)`. -/
theorem Phi_eval_mul_Phi_eval_dvd_Phi_comp_T_odd_eval_of_isCoprime_odd (r s : ℕ)
    (hcop : IsCoprime (2 * (r : ℤ) + 1) (2 * (s : ℤ) + 1)) (u : ℤ) :
    (Phi ℤ r).eval u * (Phi ℤ s).eval u ∣ (Phi ℤ (2 * s * r + s + r)).eval u := by
  have hcomp := congr_arg (fun p : ℤ[X] => p.eval u) (Phi_comp_T_odd_int s r)
  simp only [eval_mul, eval_comp] at hcomp
  rw [hcomp]
  exact mul_dvd_mul_left _ (Phi_eval_dvd_Phi_comp_T_odd_eval_of_isCoprime_odd s r hcop.symm u)

/-- If `2r + 1` and `2s + 1` are coprime, then `M_r(u) * M_s(u) ∣ M_{2sr+s+r}(u)`. -/
theorem M_eval_mul_M_eval_dvd_M_comp_T_odd_eval_of_isCoprime_odd (r s : ℕ)
    (hcop : IsCoprime (2 * (r : ℤ) + 1) (2 * (s : ℤ) + 1)) (u : ℤ) :
    (M ℤ r).eval u * (M ℤ s).eval u ∣ (M ℤ (2 * (s : ℤ) * (r : ℤ) + (s : ℤ) + (r : ℤ))).eval u := by
  have hcomp := congr_arg (fun p : ℤ[X] => p.eval u) (M_comp_T_odd_int s r)
  simp only [eval_mul, eval_comp] at hcomp
  rw [hcomp]
  exact mul_dvd_mul_left _ (M_eval_dvd_M_comp_T_odd_eval_of_isCoprime_odd s r hcop.symm u)

/-- If `2r + 1` and `2s + 1` are coprime, then `P_r(u) * P_s(u) ∣ P_{2sr+s+r}(u)`. -/
theorem P_eval_mul_P_eval_dvd_P_comp_T_odd_eval_of_isCoprime_odd (r s : ℕ)
    (hcop : IsCoprime (2 * (r : ℤ) + 1) (2 * (s : ℤ) + 1)) (u : ℤ) :
    (P ℤ r).eval u * (P ℤ s).eval u ∣ (P ℤ (2 * (s : ℤ) * (r : ℤ) + (s : ℤ) + (r : ℤ))).eval u := by
  have hcomp := congr_arg (fun p : ℤ[X] => p.eval u) (P_comp_T_odd_int s r)
  simp only [eval_mul, eval_comp] at hcomp
  rw [hcomp]
  exact mul_dvd_mul_left _ (P_eval_dvd_P_comp_T_odd_eval_of_isCoprime_odd s r hcop.symm u)

/-- Universal cross-index coprimality of `Phi_a(u)` and `M_s(u)` for ALL `a, s : ℕ` and `u : ℤ`. -/
theorem isCoprime_Phi_eval_M_eval_all (a s : ℕ) (u : ℤ) :
    IsCoprime ((Phi ℤ a).eval u) ((M ℤ s).eval u) := by
  have hR := isCoprime_Phi_eval_M_eval (2 * s * a + s + a) u
  have hPhi := congr_arg (fun p : ℤ[X] => p.eval u) (Phi_comp_T_odd_int s a)
  have hM := congr_arg (fun p : ℤ[X] => p.eval u) (M_comp_T_odd_int a s)
  simp only [eval_mul, eval_comp] at hPhi hM
  rw [show ((2 * s * a + s + a : ℕ) : ℤ) = 2 * (a : ℤ) * (s : ℤ) + (a : ℤ) + (s : ℤ) by
      push_cast; ring] at hR
  rw [hPhi, hM] at hR
  exact (hR.of_mul_left_left).of_mul_right_left

/-- Universal cross-index coprimality of `Phi_a(u)` and `P_s(u)` for ALL `a, s : ℕ` and `u : ℤ`. -/
theorem isCoprime_Phi_eval_P_eval_all (a s : ℕ) (u : ℤ) :
    IsCoprime ((Phi ℤ a).eval u) ((P ℤ s).eval u) := by
  have hR := isCoprime_Phi_eval_P_eval (2 * s * a + s + a) u
  have hPhi := congr_arg (fun p : ℤ[X] => p.eval u) (Phi_comp_T_odd_int s a)
  have hP := congr_arg (fun p : ℤ[X] => p.eval u) (P_comp_T_odd_int a s)
  simp only [eval_mul, eval_comp] at hPhi hP
  rw [show ((2 * s * a + s + a : ℕ) : ℤ) = 2 * (a : ℤ) * (s : ℤ) + (a : ℤ) + (s : ℤ) by
      push_cast; ring] at hR
  rw [hPhi, hP] at hR
  exact (hR.of_mul_left_left).of_mul_right_left

/-- Universal cross-index coprimality of `Phi_a(u)` and `U_{2s}(u)` for ALL `a, s : ℕ` and `u : ℤ`. -/
theorem isCoprime_Phi_eval_U_two_mul_eval_all (a s : ℕ) (u : ℤ) :
    IsCoprime ((Phi ℤ a).eval u) ((U ℤ (2 * (s : ℤ))).eval u) := by
  rw [U_two_mul_eq_M_mul_P, eval_mul]
  exact (isCoprime_Phi_eval_M_eval_all a s u).mul_right (isCoprime_Phi_eval_P_eval_all a s u)

/-- Universal cross-index coprimality of `M_a(u)` and `P_s(u)` for ALL `a, s : ℕ` and `u : ℤ`. -/
theorem isCoprime_M_eval_P_eval_all (a s : ℕ) (u : ℤ) :
    IsCoprime ((M ℤ a).eval u) ((P ℤ s).eval u) := by
  let R : ℤ := 2 * (s : ℤ) * (a : ℤ) + (s : ℤ) + (a : ℤ)
  have hMR_PR := isCoprime_M_eval_P_eval R u
  have hM := congr_arg (fun p : ℤ[X] => p.eval u) (M_comp_T_odd_int s a)
  have hP := congr_arg (fun p : ℤ[X] => p.eval u) (P_comp_T_odd_int a s)
  simp only [eval_mul, eval_comp] at hM hP
  rw [show 2 * (a : ℤ) * (s : ℤ) + (a : ℤ) + (s : ℤ) = R by ring] at hP
  rw [hM, hP] at hMR_PR
  exact (hMR_PR.of_mul_left_left).of_mul_right_left

/-- Pointwise coprimality of `2 * u^2 - 1` and `Phi_r(u)` for all `r : ℕ` and `u : ℤ`. -/
theorem isCoprime_two_mul_sq_sub_one_Phi_eval (r : ℕ) (u : ℤ) :
    IsCoprime (2 * u ^ 2 - 1) ((Phi ℤ r).eval u) := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u) (two_mul_X_sq_sub_one_mul_Phi_comp_sub_Phi_sq_int r)
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_ofNat] at h
  refine ⟨-((Phi ℤ r).comp (2 * X ^ 2 - 1)).eval u + ((Phi ℤ r).eval u) ^ 2, (Phi ℤ r).eval u, ?_⟩
  linear_combination -h

/-- Pointwise coprimality of `2 * u^2 - 1` and `M_r(u)` for all `r : ℕ` and `u : ℤ`. -/
theorem isCoprime_two_mul_sq_sub_one_M_eval (r : ℕ) (u : ℤ) :
    IsCoprime (2 * u ^ 2 - 1) ((M ℤ r).eval u) := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u)
    (two_mul_X_sq_sub_one_mul_M_sq_mul_P_sq_sub_Phi_comp_int r)
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_ofNat] at h
  refine ⟨-((M ℤ r).eval u) ^ 2 * ((P ℤ r).eval u) ^ 2 + ((Phi ℤ r).comp (2 * X ^ 2 - 1)).eval u,
    (M ℤ r).eval u * ((P ℤ r).eval u) ^ 2, ?_⟩
  linear_combination -h

/-- Pointwise coprimality of `2 * u^2 - 1` and `P_r(u)` for all `r : ℕ` and `u : ℤ`. -/
theorem isCoprime_two_mul_sq_sub_one_P_eval (r : ℕ) (u : ℤ) :
    IsCoprime (2 * u ^ 2 - 1) ((P ℤ r).eval u) := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u)
    (two_mul_X_sq_sub_one_mul_M_sq_mul_P_sq_sub_Phi_comp_int r)
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_ofNat] at h
  refine ⟨-((M ℤ r).eval u) ^ 2 * ((P ℤ r).eval u) ^ 2 + ((Phi ℤ r).comp (2 * X ^ 2 - 1)).eval u,
    ((M ℤ r).eval u) ^ 2 * (P ℤ r).eval u, ?_⟩
  linear_combination -h

/-- If `0 ≤ a`, `IsCoprime a b`, and `a * b` is a square in `ℤ`, then `a` is a square in `ℤ`. -/
theorem isSquare_of_isSquare_mul_left {a b : ℤ} (ha : 0 ≤ a) (hab : IsCoprime a b)
    (h : IsSquare (a * b)) : IsSquare a := by
  rcases h with ⟨c, hc⟩
  have hpow : a * b = c ^ 2 := by linear_combination hc
  obtain ⟨d, hd⟩ := exists_associated_pow_of_mul_eq_pow' hab hpow
  rw [Int.associated_iff_natAbs, Int.natAbs_eq_natAbs_iff] at hd
  rcases hd with rfl | hd
  · exact ⟨d, by ring⟩
  · refine ⟨0, ?_⟩
    nlinarith [sq_nonneg d]

/-- If `0 ≤ b`, `IsCoprime a b`, and `a * b` is a square in `ℤ`, then `b` is a square in `ℤ`. -/
theorem isSquare_of_isSquare_mul_right {a b : ℤ} (hb : 0 ≤ b) (hab : IsCoprime a b)
    (h : IsSquare (a * b)) : IsSquare b :=
  isSquare_of_isSquare_mul_left hb hab.symm (by rwa [mul_comm] at h)

/-- For `u ≥ 1` and `r : ℕ`, `1 ≤ Phi_r(u)`. -/
theorem one_le_Phi_eval (r : ℕ) {u : ℤ} (hu : 1 ≤ u) :
    1 ≤ (Phi ℤ r).eval u := by
  have h1 := self_le_T_odd_eval r hu
  rw [T_odd_eval_eq_mul_Phi_eval] at h1
  nlinarith

/-- If `2r + 1` and `2s + 1` are coprime, `u ≥ 1`, and `Phi_r(u)` is not a square,
then `Phi_r(u) * Phi_s(u)` is not a square. -/
theorem not_isSquare_Phi_eval_mul_Phi_eval_of_isCoprime_odd {r s : ℕ} {u : ℤ} (hu : 1 ≤ u)
    (hcop : IsCoprime (2 * (r : ℤ) + 1) (2 * (s : ℤ) + 1))
    (hnot : ¬ IsSquare ((Phi ℤ r).eval u)) :
    ¬ IsSquare ((Phi ℤ r).eval u * (Phi ℤ s).eval u) := by
  intro hsq
  have hpos : 0 ≤ (Phi ℤ r).eval u := by linarith [one_le_Phi_eval r hu]
  exact hnot (isSquare_of_isSquare_mul_left hpos (isCoprime_Phi_eval_of_isCoprime_odd r s hcop u) hsq)

/-- If `2r + 1` and `2s + 1` are coprime, `u ≥ 1`, and `Phi_r(u)` is not a square,
then `T_{2r+1}(u) * T_{2s+1}(u)` is not a square. -/
theorem not_isSquare_T_odd_eval_mul_T_odd_eval_of_isCoprime_odd {r s : ℕ} {u : ℤ} (hu : 1 ≤ u)
    (hcop : IsCoprime (2 * (r : ℤ) + 1) (2 * (s : ℤ) + 1))
    (hnot : ¬ IsSquare ((Phi ℤ r).eval u)) :
    ¬ IsSquare ((T ℤ (2 * (r : ℤ) + 1)).eval u * (T ℤ (2 * (s : ℤ) + 1)).eval u) := by
  intro hsq
  have h1 := T_odd_eval_eq_mul_Phi_eval r u
  have h2 := T_odd_eval_eq_mul_Phi_eval s u
  have hmul : (T ℤ (2 * (r : ℤ) + 1)).eval u * (T ℤ (2 * (s : ℤ) + 1)).eval u =
      u ^ 2 * ((Phi ℤ r).eval u * (Phi ℤ s).eval u) := by
    linear_combination (T ℤ (2 * (s : ℤ) + 1)).eval u * h1 + u * (Phi ℤ r).eval u * h2
  rw [hmul] at hsq
  exact not_isSquare_Phi_eval_mul_Phi_eval_of_isCoprime_odd hu hcop hnot
    (isSquare_of_mul_sq_eq_sq (by linarith) hsq)

/-- If `Phi_r(u)` is coprime to `2s + 1`, then `Phi_r(u)` and `Phi_s(T_{2r+1}(u))` are coprime. -/
theorem isCoprime_Phi_eval_Phi_comp_T_odd_eval_of_isCoprime {s r : ℕ} {u : ℤ}
    (hcop : IsCoprime ((Phi ℤ r).eval u) (2 * (s : ℤ) + 1)) :
    IsCoprime ((Phi ℤ r).eval u) ((Phi ℤ s).eval ((T ℤ (2 * (r : ℤ) + 1)).eval u)) := by
  refine isCoprime_of_prime_dvd ?_ (fun p hp hp1 hp2 => ?_)
  · rintro ⟨h0, h0'⟩
    rw [h0, isCoprime_zero_left] at hcop
    have hdvd : 2 * (s : ℤ) + 1 ∣ 1 := hcop.dvd
    have hle := Int.le_of_dvd (by decide) hdvd
    have hs0 : s = 0 := by omega
    subst hs0
    simp [Phi] at h0'
  · have hps := dvd_two_mul_add_one_of_dvd_Phi_eval_and_dvd_Phi_comp_T_odd_eval hp1 hp2
    exact hp.not_isUnit (hcop.isUnit_of_dvd' hp1 hps)

/-- If `u ≥ 1`, `Phi_r(u)` is coprime to `2s + 1`, and `Phi_r(u)` is not a square,
then `Phi_{2sr+s+r}(u)` is not a square. -/
theorem not_isSquare_Phi_comp_T_odd_eval_left {s r : ℕ} {u : ℤ} (hu : 1 ≤ u)
    (hcop : IsCoprime ((Phi ℤ r).eval u) (2 * (s : ℤ) + 1))
    (hnot : ¬ IsSquare ((Phi ℤ r).eval u)) :
    ¬ IsSquare ((Phi ℤ (2 * s * r + s + r)).eval u) := by
  intro hsq
  have hcomp := congr_arg (fun p : ℤ[X] => p.eval u) (Phi_comp_T_odd_int s r)
  simp only [eval_mul, eval_comp] at hcomp
  rw [hcomp] at hsq
  have hpos : 0 ≤ (Phi ℤ r).eval u := by linarith [one_le_Phi_eval r hu]
  exact hnot (isSquare_of_isSquare_mul_left hpos
    (isCoprime_Phi_eval_Phi_comp_T_odd_eval_of_isCoprime hcop) hsq)

/-- If `u ≥ 1`, `Phi_s(u)` is coprime to `2r + 1`, and `Phi_r(T_{2s+1}(u))` is not a square,
then `Phi_{2sr+s+r}(u)` is not a square. -/
theorem not_isSquare_Phi_comp_T_odd_eval_right {s r : ℕ} {u : ℤ} (hu : 1 ≤ u)
    (hcop : IsCoprime ((Phi ℤ s).eval u) (2 * (r : ℤ) + 1))
    (hnot : ¬ IsSquare ((Phi ℤ r).eval ((T ℤ (2 * (s : ℤ) + 1)).eval u))) :
    ¬ IsSquare ((Phi ℤ (2 * s * r + s + r)).eval u) := by
  intro hsq
  have hcomp := congr_arg (fun p : ℤ[X] => p.eval u) (Phi_comp_T_odd_int r s)
  simp only [eval_mul, eval_comp] at hcomp
  rw [show 2 * s * r + s + r = 2 * r * s + r + s by ring, hcomp] at hsq
  have hT : 1 ≤ (T ℤ (2 * (s : ℤ) + 1)).eval u := one_le_T_eval _ hu
  have hpos : 0 ≤ (Phi ℤ r).eval ((T ℤ (2 * (s : ℤ) + 1)).eval u) := by
    linarith [one_le_Phi_eval r hT]
  exact hnot (isSquare_of_isSquare_mul_right hpos
    (isCoprime_Phi_eval_Phi_comp_T_odd_eval_of_isCoprime hcop) hsq)

/-- If `d` is not a unit and `d ∣ u - 1`, then `d` never divides `Phi_r(u)`. -/
theorem not_dvd_Phi_eval_of_dvd_sub_one {d : ℤ} (hd : ¬ IsUnit d) (r : ℕ) {u : ℤ}
    (hu : d ∣ u - 1) : ¬ d ∣ (Phi ℤ r).eval u := by
  intro hPhi
  have hT : d ∣ (T ℤ (2 * (r : ℤ) + 1)).eval u := by
    rw [T_odd_eval_eq_mul_Phi_eval]
    exact dvd_mul_of_dvd_right hPhi u
  have hT1 : d ∣ (T ℤ (2 * (r : ℤ) + 1)).eval u - 1 := by
    rw [T_odd_eval_sub_one]
    exact dvd_mul_of_dvd_left hu _
  have h1 : d ∣ 1 := by
    have hsub := dvd_sub hT hT1
    rwa [sub_sub_cancel] at hsub
  exact hd (isUnit_of_dvd_one h1)

/-- If `d` is not a unit and `d ∣ u + 1`, then `d` never divides `Phi_r(u)`. -/
theorem not_dvd_Phi_eval_of_dvd_add_one {d : ℤ} (hd : ¬ IsUnit d) (r : ℕ) {u : ℤ}
    (hu : d ∣ u + 1) : ¬ d ∣ (Phi ℤ r).eval u := by
  intro hPhi
  have hT : d ∣ (T ℤ (2 * (r : ℤ) + 1)).eval u := by
    rw [T_odd_eval_eq_mul_Phi_eval]
    exact dvd_mul_of_dvd_right hPhi u
  have hT1 : d ∣ (T ℤ (2 * (r : ℤ) + 1)).eval u + 1 := by
    rw [T_odd_eval_add_one]
    exact dvd_mul_of_dvd_left hu _
  have h1 : d ∣ 1 := by
    have hsub := dvd_sub hT1 hT
    rwa [add_sub_cancel_left] at hsub
  exact hd (isUnit_of_dvd_one h1)

/-- If `3 ∤ u`, then `3 ∤ Phi_r(u)` for ALL `r : ℕ`. -/
theorem not_three_dvd_Phi_eval_of_not_three_dvd (r : ℕ) {u : ℤ} (hu : ¬ (3 : ℤ) ∣ u) :
    ¬ (3 : ℤ) ∣ (Phi ℤ r).eval u := by
  have hnu : ¬ IsUnit (3 : ℤ) := by decide
  have hmod : (3 : ℤ) ∣ u - 1 ∨ (3 : ℤ) ∣ u + 1 := by omega
  rcases hmod with h1 | h2
  · exact not_dvd_Phi_eval_of_dvd_sub_one hnu r h1
  · exact not_dvd_Phi_eval_of_dvd_add_one hnu r h2

/-- If `3 ∤ 2r + 1`, then `3 ∤ Phi_r(u)` for ALL `u : ℤ`. -/
theorem not_three_dvd_Phi_eval_of_not_three_dvd_two_mul_add_one (r : ℕ)
    (hr : ¬ (3 : ℤ) ∣ 2 * (r : ℤ) + 1) (u : ℤ) :
    ¬ (3 : ℤ) ∣ (Phi ℤ r).eval u := by
  by_cases hu : (3 : ℤ) ∣ u
  · exact fun hPhi => hr (dvd_two_mul_add_one_of_dvd_Phi_eval hu hPhi)
  · exact not_three_dvd_Phi_eval_of_not_three_dvd r hu

/-- If `3 ∤ u`, then `Phi_r(u)` and `3` are coprime for ALL `r : ℕ`. -/
theorem isCoprime_Phi_eval_three_of_not_three_dvd (r : ℕ) {u : ℤ} (hu : ¬ (3 : ℤ) ∣ u) :
    IsCoprime ((Phi ℤ r).eval u) (3 : ℤ) :=
  (isCoprime_prime_of_not_dvd (by decide : Nat.Prime 3)
    (not_three_dvd_Phi_eval_of_not_three_dvd r hu)).symm

/-- If `3 ∤ 2r + 1`, then `Phi_r(u)` and `3` are coprime for ALL `u : ℤ`. -/
theorem isCoprime_Phi_eval_three_of_not_three_dvd_two_mul_add_one (r : ℕ)
    (hr : ¬ (3 : ℤ) ∣ 2 * (r : ℤ) + 1) (u : ℤ) :
    IsCoprime ((Phi ℤ r).eval u) (3 : ℤ) :=
  (isCoprime_prime_of_not_dvd (by decide : Nat.Prime 3)
    (not_three_dvd_Phi_eval_of_not_three_dvd_two_mul_add_one r hr u)).symm

/-- For ANY `s : ℕ` and `u ≥ 2` with `3 ∤ u`, `Phi_{3s+1}(u)` is never a square. -/
theorem not_isSquare_Phi_three_mul_add_one_eval_of_not_three_dvd (s : ℕ) {u : ℤ}
    (hu : 2 ≤ u) (hu3 : ¬ (3 : ℤ) ∣ u) :
    ¬ IsSquare ((Phi ℤ (3 * s + 1)).eval u) := by
  have h1 : 1 ≤ u := by linarith
  have hT : 2 ≤ (T ℤ (2 * (s : ℤ) + 1)).eval u :=
    le_trans hu (self_le_T_odd_eval s h1)
  have hcop : IsCoprime ((Phi ℤ s).eval u) (2 * ((1 : ℕ) : ℤ) + 1) :=
    isCoprime_Phi_eval_three_of_not_three_dvd s hu3
  have h := not_isSquare_Phi_comp_T_odd_eval_right (s := s) (r := 1) h1 hcop
    (not_isSquare_Phi_one_eval hT)
  rwa [show 2 * s * 1 + s + 1 = 3 * s + 1 by ring] at h

/-- For ANY `s : ℕ` with `3 ∤ 2s + 1` and ANY `u ≥ 2`, `Phi_{3s+1}(u)` is never a square. -/
theorem not_isSquare_Phi_three_mul_add_one_eval_of_not_three_dvd_two_mul_add_one (s : ℕ)
    (hs : ¬ (3 : ℤ) ∣ 2 * (s : ℤ) + 1) {u : ℤ} (hu : 2 ≤ u) :
    ¬ IsSquare ((Phi ℤ (3 * s + 1)).eval u) := by
  have h1 : 1 ≤ u := by linarith
  have hT : 2 ≤ (T ℤ (2 * (s : ℤ) + 1)).eval u :=
    le_trans hu (self_le_T_odd_eval s h1)
  have hcop : IsCoprime ((Phi ℤ s).eval u) (2 * ((1 : ℕ) : ℤ) + 1) :=
    isCoprime_Phi_eval_three_of_not_three_dvd_two_mul_add_one s hs u
  have h := not_isSquare_Phi_comp_T_odd_eval_right (s := s) (r := 1) h1 hcop
    (not_isSquare_Phi_one_eval hT)
  rwa [show 2 * s * 1 + s + 1 = 3 * s + 1 by ring] at h

/-- An integer of the form `4k - 1` is never a square. -/
theorem not_isSquare_four_mul_sub_one (k : ℤ) : ¬ IsSquare (4 * k - 1) := by
  rintro ⟨r, hr⟩
  rcases Int.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have : 4 * k - 1 = 4 * (m * m) := by linear_combination hr
    omega
  · have : 4 * k - 1 = 4 * (m * m + m) + 1 := by linear_combination hr
    omega

/-- Master Odd-Index Non-Squareness Lift Theorem:
If `r : ℕ` has `(r : ℤ).negOnePow = -1` (i.e. `r` is odd), `2r + 1` is prime, and `Phi_r(v)` is
never a square for `v ≥ 2`, then for ALL `s : ℕ` and ALL `u ≥ 2` (with NO divisibility conditions
on `s` or `u`), `Phi_{2sr+s+r}(u)` is never a square. -/
theorem not_isSquare_Phi_comp_T_odd_eval_of_odd_prime {r : ℕ}
    (hr : (r : ℤ).negOnePow = -1) (hp : Nat.Prime (2 * r + 1))
    (hnot : ∀ {v : ℤ}, 2 ≤ v → ¬ IsSquare ((Phi ℤ r).eval v))
    (s : ℕ) {u : ℤ} (hu : 2 ≤ u) :
    ¬ IsSquare ((Phi ℤ (2 * s * r + s + r)).eval u) := by
  have h1 : 1 ≤ u := by linarith
  set v := (T ℤ (2 * (s : ℤ) + 1)).eval u
  have hv : 2 ≤ v := le_trans hu (self_le_T_odd_eval s h1)
  by_cases hdvd : ((2 * r + 1 : ℕ) : ℤ) ∣ (Phi ℤ s).eval u
  · rcases hdvd with ⟨a, ha⟩
    set p : ℤ := 2 * (r : ℤ) + 1
    have hp_cast : ((2 * r + 1 : ℕ) : ℤ) = p := by push_cast; ring
    rw [hp_cast] at ha
    have hPhi_pos : 1 ≤ (Phi ℤ s).eval u := one_le_Phi_eval s h1
    have hp_pos : 0 < p := by positivity
    have ha_pos : 0 < a := by nlinarith
    have hdiv := four_mul_sq_dvd_Phi_eval_sub r v
    rw [hr] at hdiv
    push_cast at hdiv
    rcases hdiv with ⟨k, hk⟩
    have hv_eq : v = u * (p * a) := by
      rw [← ha]
      exact T_odd_eval_eq_mul_Phi_eval s u
    set b : ℤ := 4 * (p * u ^ 2 * a ^ 2 * k) - 1
    have hPhi_v : (Phi ℤ r).eval v = p * b := by
      have hk' : (Phi ℤ r).eval v - -1 * p = 4 * (u * (p * a)) ^ 2 * k := by
        rw [← hv_eq]
        exact hk
      dsimp [b]
      linear_combination hk'
    have hcomp := congr_arg (fun p : ℤ[X] => p.eval u) (Phi_comp_T_odd_int r s)
    simp only [eval_mul, eval_comp] at hcomp
    have hprod : (Phi ℤ (2 * s * r + s + r)).eval u = p ^ 2 * (a * b) := by
      rw [show 2 * s * r + s + r = 2 * r * s + r + s by ring, hcomp, ha, hPhi_v]
      ring
    have hPhi_v_pos : 1 ≤ (Phi ℤ r).eval v := one_le_Phi_eval r (by linarith)
    have hb_pos : 0 ≤ b := by nlinarith
    have hcop_ab : IsCoprime a b :=
      ⟨4 * p * u ^ 2 * a * k, -1, by dsimp [b]; ring⟩
    have hnot_b : ¬ IsSquare b := not_isSquare_four_mul_sub_one (p * u ^ 2 * a ^ 2 * k)
    intro hsq
    rw [hprod] at hsq
    have hsq_ab := isSquare_of_mul_sq_eq_sq (by linarith : p ≠ 0) hsq
    exact hnot_b (isSquare_of_isSquare_mul_right hb_pos hcop_ab hsq_ab)
  · have hcop_nat := (isCoprime_prime_of_not_dvd hp hdvd).symm
    have hcop : IsCoprime ((Phi ℤ s).eval u) (2 * (r : ℤ) + 1) := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcop_nat
    exact not_isSquare_Phi_comp_T_odd_eval_right h1 hcop (hnot hv)

/-- UNCONDITIONAL NON-SQUARENESS OF `Phi_{3s+1}(u)`:
For ALL `s : ℕ` and ALL `u ≥ 2`, `Phi_{3s+1}(u)` is never a square. -/
theorem not_isSquare_Phi_three_mul_add_one_eval (s : ℕ) {u : ℤ} (hu : 2 ≤ u) :
    ¬ IsSquare ((Phi ℤ (3 * s + 1)).eval u) := by
  have h := not_isSquare_Phi_comp_T_odd_eval_of_odd_prime (r := 1)
    (by decide) (by decide) (@not_isSquare_Phi_one_eval) s hu
  rwa [show 2 * s * 1 + s + 1 = 3 * s + 1 by ring] at h

/-- For ALL `u ≥ 2`, `Phi_4(u)` is never a square. -/
theorem not_isSquare_Phi_four_eval {u : ℤ} (hu : 2 ≤ u) :
    ¬ IsSquare ((Phi ℤ 4).eval u) :=
  not_isSquare_Phi_three_mul_add_one_eval 1 hu

/-- UNCONDITIONAL NON-SQUARENESS OF `Phi_{7s+3}(u)`:
For ALL `s : ℕ` and ALL `u ≥ 2`, `Phi_{7s+3}(u)` is never a square. -/
theorem not_isSquare_Phi_seven_mul_add_three_eval (s : ℕ) {u : ℤ} (hu : 2 ≤ u) :
    ¬ IsSquare ((Phi ℤ (7 * s + 3)).eval u) := by
  have h := not_isSquare_Phi_comp_T_odd_eval_of_odd_prime (r := 3)
    (by decide) (by decide) (@not_isSquare_Phi_three_eval) s hu
  rwa [show 2 * s * 3 + s + 3 = 7 * s + 3 by ring] at h

/-- If `3 ∣ 2n + 1`, then for ALL `u ≥ 2`, `Phi_n(u)` is never a square. -/
theorem not_isSquare_Phi_eval_of_three_dvd_two_mul_add_one {n : ℕ}
    (hn : (3 : ℤ) ∣ 2 * (n : ℤ) + 1) {u : ℤ} (hu : 2 ≤ u) :
    ¬ IsSquare ((Phi ℤ n).eval u) := by
  have hmod : ∃ s : ℕ, n = 3 * s + 1 := ⟨n / 3, by omega⟩
  rcases hmod with ⟨s, rfl⟩
  exact not_isSquare_Phi_three_mul_add_one_eval s hu

/-- If `7 ∣ 2n + 1`, then for ALL `u ≥ 2`, `Phi_n(u)` is never a square. -/
theorem not_isSquare_Phi_eval_of_seven_dvd_two_mul_add_one {n : ℕ}
    (hn : (7 : ℤ) ∣ 2 * (n : ℤ) + 1) {u : ℤ} (hu : 2 ≤ u) :
    ¬ IsSquare ((Phi ℤ n).eval u) := by
  have hmod : ∃ s : ℕ, n = 7 * s + 3 := ⟨n / 7, by omega⟩
  rcases hmod with ⟨s, rfl⟩
  exact not_isSquare_Phi_seven_mul_add_three_eval s hu

private lemma zmod5_pell_obstruction :
    ∀ a b : ZMod 5, a ≠ 0 → (1 - a ^ 2) * b ^ 2 ≠ 1 := by decide

/-- If `5 ∤ u`, then `5 ∤ Phi_r(u)` for ALL `r : ℕ`. -/
theorem not_five_dvd_Phi_eval_of_not_five_dvd (r : ℕ) {u : ℤ} (hu : ¬ (5 : ℤ) ∣ u) :
    ¬ (5 : ℤ) ∣ (Phi ℤ r).eval u := by
  intro hPhi
  rcases hPhi with ⟨k, hk⟩
  have h1 := congr_arg (fun p : ℤ[X] => p.eval u)
    (Phi_sq_sub_mul_U_two_mul_add_Phi_mul_sub_Phi_int r)
  simp only [eval_sub, eval_add, eval_pow, eval_mul, eval_X, eval_one] at h1
  set z := (U ℤ (2 * (r : ℤ))).eval u
  have h2 : (1 - u ^ 2) * z ^ 2 + 25 * (u ^ 2 * k ^ 2) = 1 := by
    linear_combination h1 - u ^ 2 * ((Phi ℤ r).eval u + 5 * k) * hk
  have hmod := congr_arg (Int.cast : ℤ → ZMod 5) h2
  push_cast at hmod
  have h25 : (25 : ZMod 5) = 0 := by decide
  rw [h25, zero_mul, add_zero] at hmod
  have hu5 : (u : ZMod 5) ≠ 0 := by
    intro h0
    exact hu ((ZMod.intCast_zmod_eq_zero_iff_dvd u 5).mp h0)
  exact zmod5_pell_obstruction (u : ZMod 5) (z : ZMod 5) hu5 hmod

/-- If `5 ∤ 2r + 1`, then `5 ∤ Phi_r(u)` for ALL `u : ℤ`. -/
theorem not_five_dvd_Phi_eval_of_not_five_dvd_two_mul_add_one (r : ℕ)
    (hr : ¬ (5 : ℤ) ∣ 2 * (r : ℤ) + 1) (u : ℤ) :
    ¬ (5 : ℤ) ∣ (Phi ℤ r).eval u := by
  by_cases hu : (5 : ℤ) ∣ u
  · exact fun hPhi => hr (dvd_two_mul_add_one_of_dvd_Phi_eval hu hPhi)
  · exact not_five_dvd_Phi_eval_of_not_five_dvd r hu

/-- If `5 ∤ u`, then `Phi_r(u)` and `5` are coprime for ALL `r : ℕ`. -/
theorem isCoprime_Phi_eval_five_of_not_five_dvd (r : ℕ) {u : ℤ} (hu : ¬ (5 : ℤ) ∣ u) :
    IsCoprime ((Phi ℤ r).eval u) (5 : ℤ) :=
  (isCoprime_prime_of_not_dvd (by decide : Nat.Prime 5)
    (not_five_dvd_Phi_eval_of_not_five_dvd r hu)).symm

/-- If `5 ∤ 2r + 1`, then `Phi_r(u)` and `5` are coprime for ALL `u : ℤ`. -/
theorem isCoprime_Phi_eval_five_of_not_five_dvd_two_mul_add_one (r : ℕ)
    (hr : ¬ (5 : ℤ) ∣ 2 * (r : ℤ) + 1) (u : ℤ) :
    IsCoprime ((Phi ℤ r).eval u) (5 : ℤ) :=
  (isCoprime_prime_of_not_dvd (by decide : Nat.Prime 5)
    (not_five_dvd_Phi_eval_of_not_five_dvd_two_mul_add_one r hr u)).symm

/-- For ANY `s : ℕ` and `u ≥ 2` with `5 ∤ u`, `Phi_{5s+2}(u)` is never a square. -/
theorem not_isSquare_Phi_five_mul_add_two_eval_of_not_five_dvd (s : ℕ) {u : ℤ}
    (hu : 2 ≤ u) (hu5 : ¬ (5 : ℤ) ∣ u) :
    ¬ IsSquare ((Phi ℤ (5 * s + 2)).eval u) := by
  have h1 : 1 ≤ u := by linarith
  have hT : 2 ≤ (T ℤ (2 * (s : ℤ) + 1)).eval u :=
    le_trans hu (self_le_T_odd_eval s h1)
  have hcop : IsCoprime ((Phi ℤ s).eval u) (2 * ((2 : ℕ) : ℤ) + 1) :=
    isCoprime_Phi_eval_five_of_not_five_dvd s hu5
  have h := not_isSquare_Phi_comp_T_odd_eval_right (s := s) (r := 2) h1 hcop
    (not_isSquare_Phi_two_eval hT)
  rwa [show 2 * s * 2 + s + 2 = 5 * s + 2 by ring] at h

/-- For ANY `s : ℕ` with `5 ∤ 2s + 1` and ANY `u ≥ 2`, `Phi_{5s+2}(u)` is never a square. -/
theorem not_isSquare_Phi_five_mul_add_two_eval_of_not_five_dvd_two_mul_add_one (s : ℕ)
    (hs : ¬ (5 : ℤ) ∣ 2 * (s : ℤ) + 1) {u : ℤ} (hu : 2 ≤ u) :
    ¬ IsSquare ((Phi ℤ (5 * s + 2)).eval u) := by
  have h1 : 1 ≤ u := by linarith
  have hT : 2 ≤ (T ℤ (2 * (s : ℤ) + 1)).eval u :=
    le_trans hu (self_le_T_odd_eval s h1)
  have hcop : IsCoprime ((Phi ℤ s).eval u) (2 * ((2 : ℕ) : ℤ) + 1) :=
    isCoprime_Phi_eval_five_of_not_five_dvd_two_mul_add_one s hs u
  have h := not_isSquare_Phi_comp_T_odd_eval_right (s := s) (r := 2) h1 hcop
    (not_isSquare_Phi_two_eval hT)
  rwa [show 2 * s * 2 + s + 2 = 5 * s + 2 by ring] at h

/-- General lift from `¬ IsSquare (Phi_n(u))` to `¬ IsSquare (c * T_{2n+1}(u))` whenever
`c ≠ 0` and `IsSquare (c * u)`. -/
theorem not_isSquare_mul_T_odd_eval_of_not_isSquare_Phi_eval (n : ℕ) {u c : ℤ}
    (hu : 1 ≤ u) (hc : c ≠ 0) (hcu : IsSquare (c * u))
    (hnot : ¬ IsSquare ((Phi ℤ n).eval u)) :
    ¬ IsSquare (c * (T ℤ (2 * (n : ℤ) + 1)).eval u) := by
  rcases hcu with ⟨a, ha⟩
  have hne : a ≠ 0 := by
    intro h0
    subst h0
    have : c * u = 0 := by linarith
    rcases mul_eq_zero.mp this with rfl | rfl
    · exact hc rfl
    · linarith
  intro hsq
  have hT := T_odd_eval_eq_mul_Phi_eval n u
  have hmul : c * (T ℤ (2 * (n : ℤ) + 1)).eval u = a ^ 2 * (Phi ℤ n).eval u := by
    linear_combination c * hT + (Phi ℤ n).eval u * ha
  rw [hmul] at hsq
  exact hnot (isSquare_of_mul_sq_eq_sq hne hsq)

/-- For ANY `s : ℕ`, `u ≥ 2`, and `c ≠ 0` with `c * u` a square,
`c * T_{6s+3}(u)` is never a square. -/
theorem not_isSquare_mul_T_six_mul_add_three_eval (s : ℕ) {u c : ℤ}
    (hu : 2 ≤ u) (hc : c ≠ 0) (hcu : IsSquare (c * u)) :
    ¬ IsSquare (c * (T ℤ (6 * (s : ℤ) + 3)).eval u) := by
  have h := not_isSquare_mul_T_odd_eval_of_not_isSquare_Phi_eval (3 * s + 1)
    (by linarith) hc hcu (not_isSquare_Phi_three_mul_add_one_eval s hu)
  rwa [show 2 * ((3 * s + 1 : ℕ) : ℤ) + 1 = 6 * (s : ℤ) + 3 by push_cast; ring] at h

/-- For ANY `s : ℕ`, `u ≥ 2`, and `c ≠ 0` with `c * u` a square,
`c * T_{14s+7}(u)` is never a square. -/
theorem not_isSquare_mul_T_fourteen_mul_add_seven_eval (s : ℕ) {u c : ℤ}
    (hu : 2 ≤ u) (hc : c ≠ 0) (hcu : IsSquare (c * u)) :
    ¬ IsSquare (c * (T ℤ (14 * (s : ℤ) + 7)).eval u) := by
  have h := not_isSquare_mul_T_odd_eval_of_not_isSquare_Phi_eval (7 * s + 3)
    (by linarith) hc hcu (not_isSquare_Phi_seven_mul_add_three_eval s hu)
  rwa [show 2 * ((7 * s + 3 : ℕ) : ℤ) + 1 = 14 * (s : ℤ) + 7 by push_cast; ring] at h

private lemma zmod8_not_isSquare_five : ∀ r : ZMod 8, r * r ≠ 5 := by decide

/-- An integer of the form `8k + 5` is never a square. -/
theorem not_isSquare_eight_mul_add_five (k : ℤ) : ¬ IsSquare (8 * k + 5) := by
  rintro ⟨r, hr⟩
  have hmod := congr_arg (Int.cast : ℤ → ZMod 8) hr
  push_cast at hmod
  have h8 : (8 : ZMod 8) = 0 := by decide
  rw [h8, zero_mul, zero_add] at hmod
  exact zmod8_not_isSquare_five (r : ZMod 8) hmod.symm

lemma negOnePow_four_mul_add_one (k : ℕ) :
    ((4 * k + 1 : ℕ) : ℤ).negOnePow = -1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show ((4 * (k + 1) + 1 : ℕ) : ℤ) = ((4 * k + 1 : ℕ) : ℤ) + 4 by push_cast; ring,
        Int.negOnePow_add, ih]
    decide

lemma negOnePow_four_mul_add_two (k : ℕ) :
    ((4 * k + 2 : ℕ) : ℤ).negOnePow = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show ((4 * (k + 1) + 2 : ℕ) : ℤ) = ((4 * k + 2 : ℕ) : ℤ) + 4 by push_cast; ring,
        Int.negOnePow_add, ih]
    decide

/-- For ANY `k : ℕ` and ANY even `u : ℤ` (`2 ∣ u`), `Phi_{4k+1}(u) ≡ 5 (mod 8)` and hence
`Phi_{4k+1}(u)` is never a square. -/
theorem not_isSquare_Phi_four_mul_add_one_eval_of_two_dvd (k : ℕ) {u : ℤ}
    (hu : (2 : ℤ) ∣ u) :
    ¬ IsSquare ((Phi ℤ (4 * k + 1)).eval u) := by
  rcases hu with ⟨m, rfl⟩
  have hdiv := four_mul_sq_dvd_Phi_eval_sub (4 * k + 1) (2 * m)
  rw [negOnePow_four_mul_add_one k] at hdiv
  push_cast at hdiv
  rcases hdiv with ⟨q, hq⟩
  have hrew : (Phi ℤ (4 * k + 1)).eval (2 * m) = 8 * (2 * m ^ 2 * q - (k : ℤ) - 1) + 5 := by
    linear_combination hq
  rw [hrew]
  exact not_isSquare_eight_mul_add_five _

/-- For ANY `k : ℕ` and ANY even `u : ℤ` (`2 ∣ u`), `Phi_{4k+2}(u) ≡ 5 (mod 8)` and hence
`Phi_{4k+2}(u)` is never a square. -/
theorem not_isSquare_Phi_four_mul_add_two_eval_of_two_dvd (k : ℕ) {u : ℤ}
    (hu : (2 : ℤ) ∣ u) :
    ¬ IsSquare ((Phi ℤ (4 * k + 2)).eval u) := by
  rcases hu with ⟨m, rfl⟩
  have hdiv := four_mul_sq_dvd_Phi_eval_sub (4 * k + 2) (2 * m)
  rw [negOnePow_four_mul_add_two k] at hdiv
  push_cast at hdiv
  rcases hdiv with ⟨q, hq⟩
  have hrew : (Phi ℤ (4 * k + 2)).eval (2 * m) = 8 * (2 * m ^ 2 * q + (k : ℤ)) + 5 := by
    linear_combination hq
  rw [hrew]
  exact not_isSquare_eight_mul_add_five _

/-- Universal Prime `p ≡ 3 (mod 8)` Non-Squareness Theorem for even `u`:
If `r = 4k + 1` has `2r + 1 = 8k + 3` prime (e.g. `p = 3, 11, 19, 43, 59, 67, 83, ...`),
then for ALL `s : ℕ` and ALL even `u ≥ 1` (`2 ∣ u`), `Phi_{2sr+s+r}(u)` is never a square. -/
theorem not_isSquare_Phi_comp_T_odd_eval_of_prime_eight_mul_add_three {k : ℕ}
    (hp : Nat.Prime (2 * (4 * k + 1) + 1)) (s : ℕ) {u : ℤ}
    (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u) :
    ¬ IsSquare ((Phi ℤ (2 * s * (4 * k + 1) + s + (4 * k + 1))).eval u) := by
  set r := 4 * k + 1
  set v := (T ℤ (2 * (s : ℤ) + 1)).eval u
  have hv_even : (2 : ℤ) ∣ v := by
    dsimp [v]
    rw [T_odd_eval_eq_mul_Phi_eval]
    exact dvd_mul_of_dvd_left heven _
  have hnot_v : ¬ IsSquare ((Phi ℤ r).eval v) :=
    not_isSquare_Phi_four_mul_add_one_eval_of_two_dvd k hv_even
  by_cases hdvd : ((2 * r + 1 : ℕ) : ℤ) ∣ (Phi ℤ s).eval u
  · rcases hdvd with ⟨a, ha⟩
    set p : ℤ := 2 * (r : ℤ) + 1
    have hp_cast : ((2 * r + 1 : ℕ) : ℤ) = p := by push_cast; ring
    rw [hp_cast] at ha
    have hdiv := four_mul_sq_dvd_Phi_eval_sub r v
    rw [negOnePow_four_mul_add_one k] at hdiv
    push_cast at hdiv
    rcases hdiv with ⟨q, hq⟩
    have hv_eq : v = u * (p * a) := by
      rw [← ha]
      exact T_odd_eval_eq_mul_Phi_eval s u
    set b : ℤ := 4 * (p * u ^ 2 * a ^ 2 * q) - 1
    have hPhi_v : (Phi ℤ r).eval v = p * b := by
      have hq' : (Phi ℤ r).eval v - -1 * p = 4 * (u * (p * a)) ^ 2 * q := by
        rw [← hv_eq]
        exact hq
      dsimp [b]
      linear_combination hq'
    have hcomp := congr_arg (fun pol : ℤ[X] => pol.eval u) (Phi_comp_T_odd_int r s)
    simp only [eval_mul, eval_comp] at hcomp
    have hprod : (Phi ℤ (2 * s * r + s + r)).eval u = p ^ 2 * (a * b) := by
      rw [show 2 * s * r + s + r = 2 * r * s + r + s by ring, hcomp, ha, hPhi_v]
      ring
    have hT_pos : 1 ≤ v := one_le_T_eval _ hu
    have hPhi_v_pos : 1 ≤ (Phi ℤ r).eval v := one_le_Phi_eval r hT_pos
    have hp_pos : 0 < p := by positivity
    have hb_pos : 0 ≤ b := by nlinarith
    have hcop_ab : IsCoprime a b :=
      ⟨4 * p * u ^ 2 * a * q, -1, by dsimp [b]; ring⟩
    have hnot_b : ¬ IsSquare b := not_isSquare_four_mul_sub_one (p * u ^ 2 * a ^ 2 * q)
    intro hsq
    rw [hprod] at hsq
    have hsq_ab := isSquare_of_mul_sq_eq_sq (by linarith : p ≠ 0) hsq
    exact hnot_b (isSquare_of_isSquare_mul_right hb_pos hcop_ab hsq_ab)
  · have hcop_nat := (isCoprime_prime_of_not_dvd hp hdvd).symm
    have hcop : IsCoprime ((Phi ℤ s).eval u) (2 * (r : ℤ) + 1) := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcop_nat
    exact not_isSquare_Phi_comp_T_odd_eval_right hu hcop hnot_v

/-- For ALL `s : ℕ` and ALL odd `u ≥ 2` (`¬ 2 ∣ u`), `Phi_{5s+2}(u)` is never a square. -/
theorem not_isSquare_Phi_five_mul_add_two_eval_of_not_two_dvd (s : ℕ) {u : ℤ}
    (hu : 2 ≤ u) (hodd : ¬ (2 : ℤ) ∣ u) :
    ¬ IsSquare ((Phi ℤ (5 * s + 2)).eval u) := by
  have h1 : 1 ≤ u := by linarith
  set v := (T ℤ (2 * (s : ℤ) + 1)).eval u
  have hv : 2 ≤ v := le_trans hu (self_le_T_odd_eval s h1)
  by_cases hdvd : (5 : ℤ) ∣ (Phi ℤ s).eval u
  · rcases hdvd with ⟨a, ha⟩
    have hPhi_pos : 1 ≤ (Phi ℤ s).eval u := one_le_Phi_eval s h1
    have ha_pos : 0 ≤ a := by linarith
    have hu_odd : ∃ m : ℤ, u = 2 * m + 1 := by
      rcases Int.even_or_odd u with ⟨m, rfl⟩ | ⟨m, hm⟩
      · exact False.elim (hodd ⟨m, by ring⟩)
      · exact ⟨m, hm⟩
    rcases hu_odd with ⟨m, hm⟩
    have hdiv1 := four_mul_sq_sub_one_dvd_Phi_eval_sub_one s u
    rcases hdiv1 with ⟨d, hd⟩
    have ha_mod : a = 8 * (10 * (m ^ 2 + m) * d - 3 * a) + 5 := by
      linear_combination -5 * ha + 5 * hd + 20 * d * (u + 2 * m + 1) * hm
    have hnot_a : ¬ IsSquare a := by
      rw [ha_mod]
      exact not_isSquare_eight_mul_add_five _
    have hdiv2 := four_mul_sq_dvd_Phi_eval_sub 2 v
    have hneg2 : ((2 : ℕ) : ℤ).negOnePow = 1 := by decide
    rw [hneg2] at hdiv2
    push_cast at hdiv2
    rcases hdiv2 with ⟨k, hk⟩
    have hv_eq : v = u * (5 * a) := by
      rw [← ha]
      exact T_odd_eval_eq_mul_Phi_eval s u
    set b : ℤ := 20 * u ^ 2 * a ^ 2 * k + 1
    have hPhi_v : (Phi ℤ 2).eval v = 5 * b := by
      have hk' : (Phi ℤ 2).eval v - 1 * (2 * 2 + 1) = 4 * (u * (5 * a)) ^ 2 * k := by
        rw [← hv_eq]
        exact hk
      dsimp [b]
      linear_combination hk'
    have hcomp := congr_arg (fun p : ℤ[X] => p.eval u) (Phi_comp_T_odd_int 2 s)
    simp only [eval_mul, eval_comp] at hcomp
    have hprod : (Phi ℤ (5 * s + 2)).eval u = (5 : ℤ) ^ 2 * (a * b) := by
      rw [show 5 * s + 2 = 2 * 2 * s + 2 + s by ring, hcomp, ha, hPhi_v]
      ring
    have hcop_ab : IsCoprime a b :=
      ⟨-20 * u ^ 2 * a * k, 1, by dsimp [b]; ring⟩
    intro hsq
    rw [hprod] at hsq
    have hsq_ab := isSquare_of_mul_sq_eq_sq (by decide : (5 : ℤ) ≠ 0) hsq
    exact hnot_a (isSquare_of_isSquare_mul_left ha_pos hcop_ab hsq_ab)
  · have hcop_nat := (isCoprime_prime_of_not_dvd (by decide : Nat.Prime 5) hdvd).symm
    have hcop : IsCoprime ((Phi ℤ s).eval u) (2 * ((2 : ℕ) : ℤ) + 1) := by
      simpa using hcop_nat
    have h := not_isSquare_Phi_comp_T_odd_eval_right (s := s) (r := 2) h1 hcop
      (not_isSquare_Phi_two_eval hv)
    rwa [show 2 * s * 2 + s + 2 = 5 * s + 2 by ring] at h

/-- For ALL `s : ℕ` and ALL `u ≥ 2` with `10 ∤ u` (e.g. `u = 8`), `Phi_{5s+2}(u)` is never a square. -/
theorem not_isSquare_Phi_five_mul_add_two_eval_of_not_ten_dvd (s : ℕ) {u : ℤ}
    (hu : 2 ≤ u) (hu10 : ¬ (10 : ℤ) ∣ u) :
    ¬ IsSquare ((Phi ℤ (5 * s + 2)).eval u) := by
  by_cases h2 : (2 : ℤ) ∣ u
  · have h5 : ¬ (5 : ℤ) ∣ u := by
      intro h5
      rcases h2 with ⟨a, rfl⟩
      omega
    exact not_isSquare_Phi_five_mul_add_two_eval_of_not_five_dvd s hu h5
  · exact not_isSquare_Phi_five_mul_add_two_eval_of_not_two_dvd s hu h2

/-- If `2 ∣ u` and `n % 4 = 1 ∨ n % 4 = 2`, then `Phi_n(u)` is never a square. -/
theorem not_isSquare_Phi_eval_of_two_dvd_of_mod_four {n : ℕ}
    (hn : n % 4 = 1 ∨ n % 4 = 2) {u : ℤ} (hu : (2 : ℤ) ∣ u) :
    ¬ IsSquare ((Phi ℤ n).eval u) := by
  rcases hn with h1 | h2
  · have hmod : ∃ k : ℕ, n = 4 * k + 1 := ⟨n / 4, by omega⟩
    rcases hmod with ⟨k, rfl⟩
    exact not_isSquare_Phi_four_mul_add_one_eval_of_two_dvd k hu
  · have hmod : ∃ k : ℕ, n = 4 * k + 2 := ⟨n / 4, by omega⟩
    rcases hmod with ⟨k, rfl⟩
    exact not_isSquare_Phi_four_mul_add_two_eval_of_two_dvd k hu

/-- For ANY `k : ℕ`, even `u ≥ 1` (`2 ∣ u`), and `c ≠ 0` with `c * u` a square,
`c * T_{8k+3}(u)` is never a square. -/
theorem not_isSquare_mul_T_eight_mul_add_three_eval_of_two_dvd (k : ℕ) {u c : ℤ}
    (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u) (hc : c ≠ 0) (hcu : IsSquare (c * u)) :
    ¬ IsSquare (c * (T ℤ (8 * (k : ℤ) + 3)).eval u) := by
  have h := not_isSquare_mul_T_odd_eval_of_not_isSquare_Phi_eval (4 * k + 1)
    hu hc hcu (not_isSquare_Phi_four_mul_add_one_eval_of_two_dvd k heven)
  rwa [show 2 * ((4 * k + 1 : ℕ) : ℤ) + 1 = 8 * (k : ℤ) + 3 by push_cast; ring] at h

/-- For ANY `k : ℕ`, even `u ≥ 1` (`2 ∣ u`), and `c ≠ 0` with `c * u` a square,
`c * T_{8k+5}(u)` is never a square. -/
theorem not_isSquare_mul_T_eight_mul_add_five_eval_of_two_dvd (k : ℕ) {u c : ℤ}
    (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u) (hc : c ≠ 0) (hcu : IsSquare (c * u)) :
    ¬ IsSquare (c * (T ℤ (8 * (k : ℤ) + 5)).eval u) := by
  have h := not_isSquare_mul_T_odd_eval_of_not_isSquare_Phi_eval (4 * k + 2)
    hu hc hcu (not_isSquare_Phi_four_mul_add_two_eval_of_two_dvd k heven)
  rwa [show 2 * ((4 * k + 2 : ℕ) : ℤ) + 1 = 8 * (k : ℤ) + 5 by push_cast; ring] at h

/-- For ANY `s : ℕ`, `u ≥ 2` with `10 ∤ u` (e.g. `u = 8`), and `c ≠ 0` with `c * u` a square,
`c * T_{10s+5}(u)` is never a square. -/
theorem not_isSquare_mul_T_ten_mul_add_five_eval_of_not_ten_dvd (s : ℕ) {u c : ℤ}
    (hu : 2 ≤ u) (hu10 : ¬ (10 : ℤ) ∣ u) (hc : c ≠ 0) (hcu : IsSquare (c * u)) :
    ¬ IsSquare (c * (T ℤ (10 * (s : ℤ) + 5)).eval u) := by
  have h := not_isSquare_mul_T_odd_eval_of_not_isSquare_Phi_eval (5 * s + 2)
    (by linarith) hc hcu (not_isSquare_Phi_five_mul_add_two_eval_of_not_ten_dvd s hu hu10)
  rwa [show 2 * ((5 * s + 2 : ℕ) : ℤ) + 1 = 10 * (s : ℤ) + 5 by push_cast; ring] at h

/-- For ANY `s : ℕ` with `5 ∤ 2s + 1`, `u ≥ 2`, and `c ≠ 0` with `c * u` a square,
`c * T_{10s+5}(u)` is never a square. -/
theorem not_isSquare_mul_T_ten_mul_add_five_eval_of_not_five_dvd_two_mul_add_one (s : ℕ)
    (hs : ¬ (5 : ℤ) ∣ 2 * (s : ℤ) + 1) {u c : ℤ}
    (hu : 2 ≤ u) (hc : c ≠ 0) (hcu : IsSquare (c * u)) :
    ¬ IsSquare (c * (T ℤ (10 * (s : ℤ) + 5)).eval u) := by
  have h := not_isSquare_mul_T_odd_eval_of_not_isSquare_Phi_eval (5 * s + 2)
    (by linarith) hc hcu
    (not_isSquare_Phi_five_mul_add_two_eval_of_not_five_dvd_two_mul_add_one s hs hu)
  rwa [show 2 * ((5 * s + 2 : ℕ) : ℤ) + 1 = 10 * (s : ℤ) + 5 by push_cast; ring] at h

/-- Multiplying a `p`-powerful integer by any square preserves `p`-powerful-ness. -/
theorem intPowerfulAt_mul_sq {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : IntPowerfulAt p a) (b : ℤ) :
    IntPowerfulAt p (a * b ^ 2) := by
  intro hdvd
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hp_int.dvd_or_dvd hdvd with hpa | hpb2
  · exact dvd_mul_of_dvd_left (ha hpa) (b ^ 2)
  · have hpb : (p : ℤ) ∣ b := hp_int.dvd_of_dvd_pow hpb2
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpb 2) a

/-- Product of two `p`-powerful integers is `p`-powerful. -/
theorem intPowerfulAt_mul {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (ha : IntPowerfulAt p a) (hb : IntPowerfulAt p b) :
    IntPowerfulAt p (a * b) := by
  intro hdvd
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hp_int.dvd_or_dvd hdvd with hpa | hpb
  · exact dvd_mul_of_dvd_left (ha hpa) b
  · exact dvd_mul_of_dvd_right (hb hpb) a

/-- If `u - 1` is `p`-powerful, then `T_{2r+1}(u) - 1` is `p`-powerful for ALL `r : ℕ`. -/
theorem intPowerfulAt_T_odd_eval_sub_one {p : ℕ} (hp : p.Prime) (r : ℕ) {u : ℤ}
    (hu : IntPowerfulAt p (u - 1)) :
    IntPowerfulAt p ((T ℤ (2 * (r : ℤ) + 1)).eval u - 1) := by
  rw [T_odd_eval_sub_one]
  exact intPowerfulAt_mul_sq hp hu ((M ℤ r).eval u)

/-- If `u + 1` is `p`-powerful, then `T_{2r+1}(u) + 1` is `p`-powerful for ALL `r : ℕ`. -/
theorem intPowerfulAt_T_odd_eval_add_one {p : ℕ} (hp : p.Prime) (r : ℕ) {u : ℤ}
    (hu : IntPowerfulAt p (u + 1)) :
    IntPowerfulAt p ((T ℤ (2 * (r : ℤ) + 1)).eval u + 1) := by
  rw [T_odd_eval_add_one]
  exact intPowerfulAt_mul_sq hp hu ((P ℤ r).eval u)

/-- If `ConsecIntPowerfulAt p u` and `IntPowerfulAt p (Phi_r(u))`, then
`ConsecIntPowerfulAt p (T_{2r+1}(u))`. -/
theorem consecIntPowerfulAt_T_odd_of_Phi_eval {p : ℕ} (hp : p.Prime) (r : ℕ) {u : ℤ}
    (hu : ConsecIntPowerfulAt p u) (hPhi : IntPowerfulAt p ((Phi ℤ r).eval u)) :
    ConsecIntPowerfulAt p ((T ℤ (2 * (r : ℤ) + 1)).eval u) := by
  refine ⟨intPowerfulAt_T_odd_eval_sub_one hp r hu.1, ?_,
          intPowerfulAt_T_odd_eval_add_one hp r hu.2.2⟩
  rw [T_odd_eval_eq_mul_Phi_eval]
  exact intPowerfulAt_mul hp hu.2.1 hPhi

/-- If `u` is coprime to `2r + 1`, then `u` is coprime to `Phi_r(u)`. -/
theorem isCoprime_self_Phi_eval_of_isCoprime {r : ℕ} {u : ℤ}
    (hcop : IsCoprime u (2 * (r : ℤ) + 1)) :
    IsCoprime u ((Phi ℤ r).eval u) := by
  rcases four_mul_sq_dvd_Phi_eval_sub r u with ⟨k, hk⟩
  have hunit : IsUnit ((r : ℤ).negOnePow : ℤ) := Units.isUnit _
  have hcop' : IsCoprime u ((r : ℤ).negOnePow * (2 * (r : ℤ) + 1)) :=
    (isCoprime_mul_unit_left_right hunit u (2 * (r : ℤ) + 1)).mpr hcop
  rcases hcop' with ⟨a, b, hab⟩
  refine ⟨a - 4 * u * k * b, b, ?_⟩
  linear_combination hab + b * hk

/-- If `p` is prime, `p ∤ 2r + 1`, and `T_{2r+1}(u)` is `p`-powerful, then `Phi_r(u)` is
`p`-powerful. -/
theorem intPowerfulAt_Phi_eval_of_T_odd_eval {p r : ℕ} (hp : p.Prime) {u : ℤ}
    (hndvd : ¬ (p : ℤ) ∣ 2 * (r : ℤ) + 1)
    (hT : IntPowerfulAt p ((T ℤ (2 * (r : ℤ) + 1)).eval u)) :
    IntPowerfulAt p ((Phi ℤ r).eval u) := by
  intro hdvd
  have hpu : ¬ (p : ℤ) ∣ u := fun hu => hndvd (dvd_two_mul_add_one_of_dvd_Phi_eval hu hdvd)
  have hcop : IsCoprime ((p : ℤ) ^ 2) u :=
    (isCoprime_prime_of_not_dvd hp hpu).pow_left
  have hsq : (p : ℤ) ^ 2 ∣ u * (Phi ℤ r).eval u := by
    rw [← T_odd_eval_eq_mul_Phi_eval]
    exact hT (by rw [T_odd_eval_eq_mul_Phi_eval]; exact dvd_mul_of_dvd_right hdvd u)
  exact hcop.dvd_of_dvd_mul_left hsq

/-- If `p` is prime, `p ∤ u`, and `T_{2r+1}(u)` is `p`-powerful, then `Phi_r(u)` is `p`-powerful. -/
theorem intPowerfulAt_Phi_eval_of_T_odd_eval_of_not_dvd {p r : ℕ} (hp : p.Prime) {u : ℤ}
    (hpu : ¬ (p : ℤ) ∣ u)
    (hT : IntPowerfulAt p ((T ℤ (2 * (r : ℤ) + 1)).eval u)) :
    IntPowerfulAt p ((Phi ℤ r).eval u) := by
  intro hdvd
  have hcop : IsCoprime ((p : ℤ) ^ 2) u :=
    (isCoprime_prime_of_not_dvd hp hpu).pow_left
  have hsq : (p : ℤ) ^ 2 ∣ u * (Phi ℤ r).eval u := by
    rw [← T_odd_eval_eq_mul_Phi_eval]
    exact hT (by rw [T_odd_eval_eq_mul_Phi_eval]; exact dvd_mul_of_dvd_right hdvd u)
  exact hcop.dvd_of_dvd_mul_left hsq

/-- If `a` and `b` are coprime and `a * b` is `p`-powerful, then `a` is `p`-powerful. -/
theorem intPowerfulAt_of_mul_left {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (hcop : IsCoprime a b) (hab : IntPowerfulAt p (a * b)) :
    IntPowerfulAt p a := by
  intro hdvd
  have hpb : ¬ (p : ℤ) ∣ b := fun hpb =>
    (Nat.prime_iff_prime_int.mp hp).not_isUnit (hcop.isUnit_of_dvd' hdvd hpb)
  have hcop_p : IsCoprime ((p : ℤ) ^ 2) b :=
    (isCoprime_prime_of_not_dvd hp hpb).pow_left
  exact hcop_p.dvd_of_dvd_mul_right (hab (dvd_mul_of_dvd_left hdvd b))

/-- If `a` and `b` are coprime and `a * b` is `p`-powerful, then `b` is `p`-powerful. -/
theorem intPowerfulAt_of_mul_right {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (hcop : IsCoprime a b) (hab : IntPowerfulAt p (a * b)) :
    IntPowerfulAt p b := by
  rw [mul_comm] at hab
  exact intPowerfulAt_of_mul_left hp hcop.symm hab

/-- If `Phi_r(u)` is coprime to `2s + 1` and `Phi_{2sr+s+r}(u)` is `p`-powerful, then
`Phi_r(u)` is `p`-powerful. -/
theorem intPowerfulAt_Phi_comp_T_odd_left {p s r : ℕ} (hp : p.Prime) {u : ℤ}
    (hcop : IsCoprime ((Phi ℤ r).eval u) (2 * (s : ℤ) + 1))
    (hPhi : IntPowerfulAt p ((Phi ℤ (2 * s * r + s + r)).eval u)) :
    IntPowerfulAt p ((Phi ℤ r).eval u) := by
  have hcomp := congr_arg (fun pol : ℤ[X] => pol.eval u) (Phi_comp_T_odd_int s r)
  simp only [eval_mul, eval_comp] at hcomp
  rw [hcomp] at hPhi
  exact intPowerfulAt_of_mul_left hp
    (isCoprime_Phi_eval_Phi_comp_T_odd_eval_of_isCoprime hcop) hPhi

/-- If `Phi_r(u)` is coprime to `2s + 1` and `Phi_{2sr+s+r}(u)` is `p`-powerful, then
`Phi_s(T_{2r+1}(u))` is `p`-powerful. -/
theorem intPowerfulAt_Phi_comp_T_odd_right {p s r : ℕ} (hp : p.Prime) {u : ℤ}
    (hcop : IsCoprime ((Phi ℤ r).eval u) (2 * (s : ℤ) + 1))
    (hPhi : IntPowerfulAt p ((Phi ℤ (2 * s * r + s + r)).eval u)) :
    IntPowerfulAt p ((Phi ℤ s).eval ((T ℤ (2 * (r : ℤ) + 1)).eval u)) := by
  have hcomp := congr_arg (fun pol : ℤ[X] => pol.eval u) (Phi_comp_T_odd_int s r)
  simp only [eval_mul, eval_comp] at hcomp
  rw [hcomp] at hPhi
  exact intPowerfulAt_of_mul_right hp
    (isCoprime_Phi_eval_Phi_comp_T_odd_eval_of_isCoprime hcop) hPhi

/-- If `8k + 3` is prime (e.g. `p = 3, 11, 19, 43, 59, 67, 83, ...`), then for ALL `s : ℕ`,
ALL even `u ≥ 1` (`2 ∣ u`), and ALL `c ≠ 0` with `c * u` a square,
`c * T_{(8k+3)(2s+1)}(u)` is never a square. -/
theorem not_isSquare_mul_T_odd_mul_of_prime_eight_mul_add_three {k : ℕ}
    (hp : Nat.Prime (2 * (4 * k + 1) + 1)) (s : ℕ) {u c : ℤ}
    (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u) (hc : c ≠ 0) (hcu : IsSquare (c * u)) :
    ¬ IsSquare (c * (T ℤ ((8 * (k : ℤ) + 3) * (2 * (s : ℤ) + 1))).eval u) := by
  have h := not_isSquare_mul_T_odd_eval_of_not_isSquare_Phi_eval
    (2 * s * (4 * k + 1) + s + (4 * k + 1)) hu hc hcu
    (not_isSquare_Phi_comp_T_odd_eval_of_prime_eight_mul_add_three hp s hu heven)
  rwa [show 2 * ((2 * s * (4 * k + 1) + s + (4 * k + 1) : ℕ) : ℤ) + 1 =
    (8 * (k : ℤ) + 3) * (2 * (s : ℤ) + 1) by push_cast; ring] at h

/-- Universal polynomial identity in `ℤ[X]`:
`M_{4k+3}(X) + 1 = 4 * X * (X + 1) * P_{2k+1}(X) * U_k(2 * X^2 - 1)`. -/
theorem M_four_mul_add_three_add_one_int (k : ℕ) :
    M ℤ (4 * (k : ℤ) + 3) + 1 =
      4 * X * (X + 1) * P ℤ (2 * (k : ℤ) + 1) * (U ℤ (k : ℤ)).comp (2 * X ^ 2 - 1) := by
  have h1 := M_two_mul_add_one_add_one_int (2 * (k : ℤ) + 1)
  have h2 := U_two_mul_add_one_eq_two_mul_X_mul_U_comp_int k
  rw [show 2 * (2 * (k : ℤ) + 1) + 1 = 4 * (k : ℤ) + 3 by ring] at h1
  linear_combination h1 + 2 * (X + 1) * P ℤ (2 * (k : ℤ) + 1) * h2

/-- UNCONDITIONAL NON-SQUARENESS OF `M_{4k+3}(u)`:
For ALL `k : ℕ` and ALL `u : ℤ` (with ZERO hypotheses on `k` or `u`),
`M_{4k+3}(u) ≡ 3 (mod 4)` and hence `M_{4k+3}(u)` is never a square. -/
theorem not_isSquare_M_four_mul_add_three_eval (k : ℕ) (u : ℤ) :
    ¬ IsSquare ((M ℤ (4 * (k : ℤ) + 3)).eval u) := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u) (M_four_mul_add_three_add_one_int k)
  simp only [eval_add, eval_one, eval_mul, eval_ofNat, eval_X, eval_comp, eval_sub, eval_pow] at h
  have hrew : (M ℤ (4 * (k : ℤ) + 3)).eval u =
      4 * (u * (u + 1) * (P ℤ (2 * (k : ℤ) + 1)).eval u * (U ℤ (k : ℤ)).eval (2 * u ^ 2 - 1)) - 1 := by
    linear_combination h
  rw [hrew]
  exact not_isSquare_four_mul_sub_one _

/-- Universal polynomial identity in `ℤ[X]`:
`U_{4r+2}(X) + 1 = M_{2r+1}(X) * P_{2r+1}(X) + 1 = 4 * X^2 * Phi_r(X) * U_r(2 * X^2 - 1)`. -/
theorem U_four_mul_add_two_add_one_int (r : ℕ) :
    U ℤ (4 * (r : ℤ) + 2) + 1 =
      4 * X ^ 2 * Phi ℤ r * (U ℤ (r : ℤ)).comp (2 * X ^ 2 - 1) := by
  have h1 := congr_arg (fun p : ℤ[X] => p.comp (2 * X ^ 2 - 1))
    (M_two_mul_add_one_add_one_int (r : ℤ))
  simp only [add_comp, one_comp, mul_comp, ofNat_comp, X_comp] at h1
  have hU := U_two_mul_eq_M_comp_two_mul_X_sq_sub_one_int (2 * (r : ℤ) + 1)
  rw [show 2 * (2 * (r : ℤ) + 1) = 4 * (r : ℤ) + 2 by ring] at hU
  rw [← hU, ← Phi_eq_P_comp_two_mul_X_sq_sub_one_int r] at h1
  linear_combination h1

/-- UNCONDITIONAL NON-SQUARENESS OF `U_{4r+2}(u) = M_{2r+1}(u) * P_{2r+1}(u)`:
For ALL `r : ℕ` and ALL `u : ℤ` (with ZERO hypotheses on `r` or `u`),
`U_{4r+2}(u)` is never a square. -/
theorem not_isSquare_U_four_mul_add_two_eval (r : ℕ) (u : ℤ) :
    ¬ IsSquare ((U ℤ (4 * (r : ℤ) + 2)).eval u) := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u) (U_four_mul_add_two_add_one_int r)
  simp only [eval_add, eval_one, eval_mul, eval_ofNat, eval_pow, eval_X, eval_comp, eval_sub] at h
  have hrew : (U ℤ (4 * (r : ℤ) + 2)).eval u =
      4 * (u ^ 2 * (Phi ℤ r).eval u * (U ℤ (r : ℤ)).eval (2 * u ^ 2 - 1)) - 1 := by
    linear_combination h
  rw [hrew]
  exact not_isSquare_four_mul_sub_one _

/-- For ALL `r : ℕ` and ALL `u : ℤ`, `M_{2r+1}(u) * P_{2r+1}(u)` is never a square, and in
particular `M_{2r+1}(u)` and `P_{2r+1}(u)` can NEVER both be squares. -/
theorem not_isSquare_M_odd_eval_mul_P_odd_eval (r : ℕ) (u : ℤ) :
    ¬ IsSquare ((M ℤ (2 * (r : ℤ) + 1)).eval u * (P ℤ (2 * (r : ℤ) + 1)).eval u) := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u) (U_two_mul_eq_M_mul_P ℤ (2 * (r : ℤ) + 1))
  simp only [eval_mul] at h
  rw [show 2 * (2 * (r : ℤ) + 1) = 4 * (r : ℤ) + 2 by ring] at h
  rw [← h]
  exact not_isSquare_U_four_mul_add_two_eval r u

/-- For ALL `r : ℤ` and ALL odd `u : ℤ` (`¬ 2 ∣ u`), `M_{2r+1}(u) ≡ 3 (mod 4)` and hence
`M_{2r+1}(u)` is never a square. -/
theorem not_isSquare_M_odd_eval_of_not_two_dvd (r : ℤ) {u : ℤ} (hodd : ¬ (2 : ℤ) ∣ u) :
    ¬ IsSquare ((M ℤ (2 * r + 1)).eval u) := by
  have hu_odd : ∃ m : ℤ, u = 2 * m + 1 := by
    rcases Int.even_or_odd u with ⟨m, rfl⟩ | ⟨m, hm⟩
    · exact False.elim (hodd ⟨m, by ring⟩)
    · exact ⟨m, hm⟩
  rcases hu_odd with ⟨m, rfl⟩
  have h := congr_arg (fun p : ℤ[X] => p.eval (2 * m + 1)) (M_two_mul_add_one_add_one_int r)
  simp only [eval_add, eval_one, eval_mul, eval_ofNat, eval_X] at h
  have hrew : (M ℤ (2 * r + 1)).eval (2 * m + 1) =
      4 * ((m + 1) * (P ℤ r).eval (2 * m + 1) * (U ℤ r).eval (2 * m + 1)) - 1 := by
    linear_combination h
  rw [hrew]
  exact not_isSquare_four_mul_sub_one _

/-- Explicit evaluation of `M_2(u)`: `M_2(u) = (2u + 1)^2 - 2(u + 1)`. -/
theorem M_two_eval_eq_sq_sub (u : ℤ) :
    (M ℤ 2).eval u = (2 * u + 1) ^ 2 - 2 * (u + 1) := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u) (M_two_mul_eq_sq_sub_int 1)
  simp only [show (2 : ℤ) * 1 = 2 by rfl, show (1 : ℤ) - 1 = 0 by rfl,
    eval_sub, eval_pow, eval_mul, eval_add, eval_X, eval_one, eval_ofNat, U_zero] at h
  have hM1 : (M ℤ 1).eval u = 2 * u + 1 := by simp [M]
  rw [hM1] at h
  linear_combination h

/-- Explicit evaluation of `P_2(u)`: `P_2(u) = (2u - 1)^2 + 2(u - 1)`. -/
theorem P_two_eval_eq_sq_add (u : ℤ) :
    (P ℤ 2).eval u = (2 * u - 1) ^ 2 + 2 * (u - 1) := by
  have h := congr_arg (fun p : ℤ[X] => p.eval u) (P_two_mul_eq_sq_add_int 1)
  simp only [show (2 : ℤ) * 1 = 2 by rfl, show (1 : ℤ) - 1 = 0 by rfl,
    eval_add, eval_pow, eval_mul, eval_sub, eval_X, eval_one, eval_ofNat, U_zero] at h
  have hP1 : (P ℤ 1).eval u = 2 * u - 1 := by simp [P]
  rw [hP1] at h
  linear_combination h

/-- For `u ≥ 1`, `M_2(u)` lies strictly between `(2u)^2` and `(2u + 1)^2`, hence is never
an integer square. -/
theorem not_isSquare_M_two_eval {u : ℤ} (hu : 1 ≤ u) :
    ¬ IsSquare ((M ℤ 2).eval u) := by
  rw [M_two_eval_eq_sq_sub]
  rintro ⟨s, hs⟩
  have hsq : (s.natAbs : ℤ) ^ 2 = (2 * u + 1) ^ 2 - 2 * (u + 1) := by
    rw [Int.natAbs_sq]
    linarith
  have hpos1 : 0 ≤ 2 * u := by linarith
  have hpos2 : 0 ≤ (s.natAbs : ℤ) := Int.natCast_nonneg _
  have h1 : 2 * u < (s.natAbs : ℤ) := by nlinarith
  have h2 : (s.natAbs : ℤ) < 2 * u + 1 := by nlinarith
  linarith

/-- For `u ≥ 2`, `P_2(u)` lies strictly between `(2u - 1)^2` and `(2u)^2`, hence is never
an integer square. -/
theorem not_isSquare_P_two_eval {u : ℤ} (hu : 2 ≤ u) :
    ¬ IsSquare ((P ℤ 2).eval u) := by
  rw [P_two_eval_eq_sq_add]
  rintro ⟨s, hs⟩
  have hsq : (s.natAbs : ℤ) ^ 2 = (2 * u - 1) ^ 2 + 2 * (u - 1) := by
    rw [Int.natAbs_sq]
    linarith
  have hpos1 : 0 ≤ 2 * u - 1 := by linarith
  have hpos2 : 0 ≤ (s.natAbs : ℤ) := Int.natCast_nonneg _
  have h1 : 2 * u - 1 < (s.natAbs : ℤ) := by nlinarith
  have h2 : (s.natAbs : ℤ) < 2 * u := by nlinarith
  linarith

/-- Positivity `1 ≤ M_r(u)` for all `r : ℕ` and `u ≥ 1`. -/
theorem one_le_M_eval (r : ℕ) {u : ℤ} (hu : 1 ≤ u) :
    1 ≤ (M ℤ r).eval u := by
  rcases r with _ | s
  · simp [M]
  · have h1 := add_one_le_U_eval (s + 1) hu
    have h2 := add_one_le_U_eval s hu
    have hM : (M ℤ (s + 1 : ℕ)).eval u = (U ℤ (s + 1 : ℕ)).eval u + (U ℤ s).eval u := by
      simp [M]
    linarith

/-- Positivity `1 ≤ P_r(u)` for all `r : ℕ` and `u ≥ 1`. -/
theorem one_le_P_eval (r : ℕ) {u : ℤ} (hu : 1 ≤ u) :
    1 ≤ (P ℤ r).eval u := by
  have hM := one_le_M_eval r hu
  have hU := add_one_le_U_eval (2 * r) hu
  have hprod := congr_arg (fun p : ℤ[X] => p.eval u) (U_two_mul_eq_M_mul_P ℤ r)
  simp only [eval_mul] at hprod
  push_cast at hU
  nlinarith

/-- If `u ≥ 1` and `M_r(u)` is not a square, then `U_{2r}(u)` is not a square. -/
theorem not_isSquare_U_two_mul_eval_of_not_isSquare_M_eval (r : ℕ) {u : ℤ} (hu : 1 ≤ u)
    (hnot : ¬ IsSquare ((M ℤ r).eval u)) :
    ¬ IsSquare ((U ℤ (2 * (r : ℤ))).eval u) := by
  intro hsq
  have hprod := congr_arg (fun p : ℤ[X] => p.eval u) (U_two_mul_eq_M_mul_P ℤ r)
  simp only [eval_mul] at hprod
  rw [hprod] at hsq
  have hpos : 0 ≤ (M ℤ r).eval u := by linarith [one_le_M_eval r hu]
  exact hnot (isSquare_of_isSquare_mul_left hpos (isCoprime_M_eval_P_eval r u) hsq)

/-- If `u ≥ 1` and `P_r(u)` is not a square, then `U_{2r}(u)` is not a square. -/
theorem not_isSquare_U_two_mul_eval_of_not_isSquare_P_eval (r : ℕ) {u : ℤ} (hu : 1 ≤ u)
    (hnot : ¬ IsSquare ((P ℤ r).eval u)) :
    ¬ IsSquare ((U ℤ (2 * (r : ℤ))).eval u) := by
  intro hsq
  have hprod := congr_arg (fun p : ℤ[X] => p.eval u) (U_two_mul_eq_M_mul_P ℤ r)
  simp only [eval_mul] at hprod
  rw [hprod] at hsq
  have hpos : 0 ≤ (P ℤ r).eval u := by linarith [one_le_P_eval r hu]
  exact hnot (isSquare_of_isSquare_mul_right hpos (isCoprime_M_eval_P_eval r u) hsq)

/-- For ALL `u ≥ 1`, `U_4(u)` is never a square. -/
theorem not_isSquare_U_four_eval {u : ℤ} (hu : 1 ≤ u) :
    ¬ IsSquare ((U ℤ 4).eval u) := by
  have h := not_isSquare_U_two_mul_eval_of_not_isSquare_M_eval 2 hu (not_isSquare_M_two_eval hu)
  rwa [show (2 : ℤ) * (2 : ℕ) = 4 by rfl] at h

/-- Quadratic composition identity `U_{2r}(2 * X^2 - 1) = U_{2r}(X) * Phi_r(X)` in `ℤ[X]`. -/
theorem U_two_mul_comp_two_mul_X_sq_sub_one_int (r : ℕ) :
    (U ℤ (2 * (r : ℤ))).comp (2 * X ^ 2 - 1) = U ℤ (2 * (r : ℤ)) * Phi ℤ r := by
  have h := congr_arg (fun p : ℤ[X] => p.comp (2 * X ^ 2 - 1)) (U_two_mul_eq_M_mul_P ℤ r)
  simp only [mul_comp] at h
  rw [h, ← U_two_mul_eq_M_comp_two_mul_X_sq_sub_one_int, ← Phi_eq_P_comp_two_mul_X_sq_sub_one_int]

/-- Factorization `U_{4r+1}(X) = 2 * X * U_{2r}(X) * Phi_r(X)` in `ℤ[X]`. -/
theorem U_four_mul_add_one_eq_two_mul_X_mul_U_two_mul_mul_Phi_int (r : ℕ) :
    U ℤ (4 * (r : ℤ) + 1) = 2 * X * U ℤ (2 * (r : ℤ)) * Phi ℤ r := by
  have h1 := U_two_mul_add_one_eq_two_mul_X_mul_U_comp_int (2 * r)
  push_cast at h1
  rw [show 2 * (2 * (r : ℤ)) + 1 = 4 * (r : ℤ) + 1 by ring,
      U_two_mul_comp_two_mul_X_sq_sub_one_int r] at h1
  linear_combination h1

/-- Complete 4-factor decomposition `U_{4r+1}(X) = 2 * X * M_r(X) * P_r(X) * Phi_r(X)` in `ℤ[X]`. -/
theorem U_four_mul_add_one_eq_two_mul_X_mul_M_mul_P_mul_Phi_int (r : ℕ) :
    U ℤ (4 * (r : ℤ) + 1) = 2 * X * M ℤ r * P ℤ r * Phi ℤ r := by
  rw [U_four_mul_add_one_eq_two_mul_X_mul_U_two_mul_mul_Phi_int, U_two_mul_eq_M_mul_P]
  ring

/-- If `u ≥ 1`, `c ≠ 0`, `2 * c * u` is a square, and `U_{2r}(u)` is not a square,
then `c * U_{4r+1}(u)` is never a square. -/
theorem not_isSquare_mul_U_four_mul_add_one_eval_of_not_isSquare_U_two_mul_eval (r : ℕ) {u c : ℤ}
    (hu : 1 ≤ u) (hc : c ≠ 0) (hcu : IsSquare (2 * c * u))
    (hnot : ¬ IsSquare ((U ℤ (2 * (r : ℤ))).eval u)) :
    ¬ IsSquare (c * (U ℤ (4 * (r : ℤ) + 1)).eval u) := by
  rcases hcu with ⟨a, ha⟩
  have hne : a ≠ 0 := by
    intro h0
    subst h0
    have : 2 * c * u = 0 := by linarith
    rcases mul_eq_zero.mp this with h2c | rfl
    · rcases mul_eq_zero.mp h2c with h2 | rfl
      · omega
      · exact hc rfl
    · linarith
  intro hsq
  have hU := congr_arg (fun p : ℤ[X] => p.eval u)
    (U_four_mul_add_one_eq_two_mul_X_mul_U_two_mul_mul_Phi_int r)
  simp only [eval_mul, eval_ofNat, eval_X] at hU
  have hmul : c * (U ℤ (4 * (r : ℤ) + 1)).eval u =
      a ^ 2 * ((U ℤ (2 * (r : ℤ))).eval u * (Phi ℤ r).eval u) := by
    linear_combination c * hU + (U ℤ (2 * (r : ℤ))).eval u * (Phi ℤ r).eval u * ha
  rw [hmul] at hsq
  have hsq_prod := isSquare_of_mul_sq_eq_sq hne hsq
  have hpos : 0 ≤ (U ℤ (2 * (r : ℤ))).eval u := by
    have := add_one_le_U_eval (2 * r) hu
    push_cast at this
    linarith
  exact hnot (isSquare_of_isSquare_mul_left hpos
    (isCoprime_Phi_eval_U_two_mul_eval_all r r u).symm hsq_prod)

/-- If `u ≥ 1`, `c ≠ 0`, `2 * c * u` is a square, and `Phi_r(u)` is not a square,
then `c * U_{4r+1}(u)` is never a square. -/
theorem not_isSquare_mul_U_four_mul_add_one_eval_of_not_isSquare_Phi_eval (r : ℕ) {u c : ℤ}
    (hu : 1 ≤ u) (hc : c ≠ 0) (hcu : IsSquare (2 * c * u))
    (hnot : ¬ IsSquare ((Phi ℤ r).eval u)) :
    ¬ IsSquare (c * (U ℤ (4 * (r : ℤ) + 1)).eval u) := by
  rcases hcu with ⟨a, ha⟩
  have hne : a ≠ 0 := by
    intro h0
    subst h0
    have : 2 * c * u = 0 := by linarith
    rcases mul_eq_zero.mp this with h2c | rfl
    · rcases mul_eq_zero.mp h2c with h2 | rfl
      · omega
      · exact hc rfl
    · linarith
  intro hsq
  have hU := congr_arg (fun p : ℤ[X] => p.eval u)
    (U_four_mul_add_one_eq_two_mul_X_mul_U_two_mul_mul_Phi_int r)
  simp only [eval_mul, eval_ofNat, eval_X] at hU
  have hmul : c * (U ℤ (4 * (r : ℤ) + 1)).eval u =
      a ^ 2 * ((U ℤ (2 * (r : ℤ))).eval u * (Phi ℤ r).eval u) := by
    linear_combination c * hU + (U ℤ (2 * (r : ℤ))).eval u * (Phi ℤ r).eval u * ha
  rw [hmul] at hsq
  have hsq_prod := isSquare_of_mul_sq_eq_sq hne hsq
  have hpos : 0 ≤ (Phi ℤ r).eval u := by linarith [one_le_Phi_eval r hu]
  exact hnot (isSquare_of_isSquare_mul_right hpos
    (isCoprime_Phi_eval_U_two_mul_eval_all r r u).symm hsq_prod)

/-- For ALL `k : ℕ`, `u ≥ 1`, and `c ≠ 0` with `2 * c * u` a square,
`c * U_{8k+5}(u)` is never a square. -/
theorem not_isSquare_mul_U_eight_mul_add_five_eval (k : ℕ) {u c : ℤ}
    (hu : 1 ≤ u) (hc : c ≠ 0) (hcu : IsSquare (2 * c * u)) :
    ¬ IsSquare (c * (U ℤ (8 * (k : ℤ) + 5)).eval u) := by
  have hnotU : ¬ IsSquare ((U ℤ (2 * ((2 * k + 1 : ℕ) : ℤ))).eval u) := by
    have h := not_isSquare_U_four_mul_add_two_eval k u
    rwa [show 4 * (k : ℤ) + 2 = 2 * ((2 * k + 1 : ℕ) : ℤ) by push_cast; ring] at h
  have h := not_isSquare_mul_U_four_mul_add_one_eval_of_not_isSquare_U_two_mul_eval
    (2 * k + 1) hu hc hcu hnotU
  rwa [show 4 * ((2 * k + 1 : ℕ) : ℤ) + 1 = 8 * (k : ℤ) + 5 by push_cast; ring] at h

/-- For ALL `s : ℕ`, `u ≥ 2`, and `c ≠ 0` with `2 * c * u` a square,
`c * U_{12s+5}(u)` is never a square. -/
theorem not_isSquare_mul_U_twelve_mul_add_five_eval (s : ℕ) {u c : ℤ}
    (hu : 2 ≤ u) (hc : c ≠ 0) (hcu : IsSquare (2 * c * u)) :
    ¬ IsSquare (c * (U ℤ (12 * (s : ℤ) + 5)).eval u) := by
  have h := not_isSquare_mul_U_four_mul_add_one_eval_of_not_isSquare_Phi_eval
    (3 * s + 1) (by linarith) hc hcu (not_isSquare_Phi_three_mul_add_one_eval s hu)
  rwa [show 4 * ((3 * s + 1 : ℕ) : ℤ) + 1 = 12 * (s : ℤ) + 5 by push_cast; ring] at h

/-- If `M_r(u)` is coprime to `2s + 1`, then `M_r(u)` is coprime to `M_s(T_{2r+1}(u))`. -/
theorem isCoprime_M_eval_M_comp_T_odd_eval_of_isCoprime {r s : ℕ} {u : ℤ}
    (hcop : IsCoprime ((M ℤ r).eval u) (2 * (s : ℤ) + 1)) :
    IsCoprime ((M ℤ r).eval u) ((M ℤ s).eval ((T ℤ (2 * (r : ℤ) + 1)).eval u)) := by
  set v := (T ℤ (2 * (r : ℤ) + 1)).eval u
  have hsub : v - 1 ∣ (M ℤ s).eval v - (M ℤ s).eval 1 := sub_dvd_eval_sub v 1 (M ℤ s)
  rw [M_eval_one] at hsub
  have hv1 : v - 1 = (u - 1) * ((M ℤ r).eval u) ^ 2 := T_odd_eval_sub_one r u
  rw [hv1] at hsub
  rcases hsub with ⟨k, hk⟩
  rcases hcop with ⟨a, b, hab⟩
  refine ⟨a - b * (u - 1) * (M ℤ r).eval u * k, b, ?_⟩
  linear_combination hab + b * hk

/-- If `P_r(u)` is coprime to `2s + 1`, then `P_r(u)` is coprime to `P_s(T_{2r+1}(u))`. -/
theorem isCoprime_P_eval_P_comp_T_odd_eval_of_isCoprime {r s : ℕ} {u : ℤ}
    (hcop : IsCoprime ((P ℤ r).eval u) (2 * (s : ℤ) + 1)) :
    IsCoprime ((P ℤ r).eval u) ((P ℤ s).eval ((T ℤ (2 * (r : ℤ) + 1)).eval u)) := by
  set v := (T ℤ (2 * (r : ℤ) + 1)).eval u
  have hsub : v - (-1) ∣ (P ℤ s).eval v - (P ℤ s).eval (-1) := sub_dvd_eval_sub v (-1) (P ℤ s)
  rw [sub_neg_eq_add, P_eval_neg_one] at hsub
  have hv1 : v + 1 = (u + 1) * ((P ℤ r).eval u) ^ 2 := T_odd_eval_add_one r u
  rw [hv1] at hsub
  rcases hsub with ⟨k, hk⟩
  have hunit : IsUnit ((s : ℤ).negOnePow : ℤ) := Units.isUnit _
  have hcop' : IsCoprime ((P ℤ r).eval u) ((s : ℤ).negOnePow * (2 * (s : ℤ) + 1)) :=
    (isCoprime_mul_unit_left_right hunit ((P ℤ r).eval u) (2 * (s : ℤ) + 1)).mpr hcop
  rcases hcop' with ⟨a, b, hab⟩
  refine ⟨a - b * (u + 1) * (P ℤ r).eval u * k, b, ?_⟩
  linear_combination hab + b * hk

/-- If `u ≥ 1`, `M_r(u)` is coprime to `2s + 1`, and `M_r(u)` is not a square,
then `M_{2sr+s+r}(u)` is not a square. -/
theorem not_isSquare_M_comp_T_odd_eval_left {s r : ℕ} {u : ℤ} (hu : 1 ≤ u)
    (hcop : IsCoprime ((M ℤ r).eval u) (2 * (s : ℤ) + 1))
    (hnot : ¬ IsSquare ((M ℤ r).eval u)) :
    ¬ IsSquare ((M ℤ (2 * (s : ℤ) * (r : ℤ) + (s : ℤ) + (r : ℤ))).eval u) := by
  intro hsq
  have hcomp := congr_arg (fun p : ℤ[X] => p.eval u) (M_comp_T_odd_int s r)
  simp only [eval_mul, eval_comp] at hcomp
  rw [hcomp] at hsq
  have hpos : 0 ≤ (M ℤ r).eval u := by linarith [one_le_M_eval r hu]
  exact hnot (isSquare_of_isSquare_mul_left hpos
    (isCoprime_M_eval_M_comp_T_odd_eval_of_isCoprime hcop) hsq)

/-- If `u ≥ 1`, `M_s(u)` is coprime to `2r + 1`, and `M_r(T_{2s+1}(u))` is not a square,
then `M_{2sr+s+r}(u)` is not a square. -/
theorem not_isSquare_M_comp_T_odd_eval_right {s r : ℕ} {u : ℤ} (hu : 1 ≤ u)
    (hcop : IsCoprime ((M ℤ s).eval u) (2 * (r : ℤ) + 1))
    (hnot : ¬ IsSquare ((M ℤ r).eval ((T ℤ (2 * (s : ℤ) + 1)).eval u))) :
    ¬ IsSquare ((M ℤ (2 * (s : ℤ) * (r : ℤ) + (s : ℤ) + (r : ℤ))).eval u) := by
  intro hsq
  have hcomp := congr_arg (fun p : ℤ[X] => p.eval u) (M_comp_T_odd_int r s)
  simp only [eval_mul, eval_comp] at hcomp
  rw [show 2 * (s : ℤ) * (r : ℤ) + (s : ℤ) + (r : ℤ) =
    2 * (r : ℤ) * (s : ℤ) + (r : ℤ) + (s : ℤ) by ring, hcomp] at hsq
  have hT : 1 ≤ (T ℤ (2 * (s : ℤ) + 1)).eval u := one_le_T_eval _ hu
  have hpos : 0 ≤ (M ℤ r).eval ((T ℤ (2 * (s : ℤ) + 1)).eval u) := by
    linarith [one_le_M_eval r hT]
  exact hnot (isSquare_of_isSquare_mul_right hpos
    (isCoprime_M_eval_M_comp_T_odd_eval_of_isCoprime hcop) hsq)

/-- If `u ≥ 1`, `P_r(u)` is coprime to `2s + 1`, and `P_r(u)` is not a square,
then `P_{2sr+s+r}(u)` is not a square. -/
theorem not_isSquare_P_comp_T_odd_eval_left {s r : ℕ} {u : ℤ} (hu : 1 ≤ u)
    (hcop : IsCoprime ((P ℤ r).eval u) (2 * (s : ℤ) + 1))
    (hnot : ¬ IsSquare ((P ℤ r).eval u)) :
    ¬ IsSquare ((P ℤ (2 * (s : ℤ) * (r : ℤ) + (s : ℤ) + (r : ℤ))).eval u) := by
  intro hsq
  have hcomp := congr_arg (fun p : ℤ[X] => p.eval u) (P_comp_T_odd_int s r)
  simp only [eval_mul, eval_comp] at hcomp
  rw [hcomp] at hsq
  have hpos : 0 ≤ (P ℤ r).eval u := by linarith [one_le_P_eval r hu]
  exact hnot (isSquare_of_isSquare_mul_left hpos
    (isCoprime_P_eval_P_comp_T_odd_eval_of_isCoprime hcop) hsq)

/-- If `u ≥ 1`, `P_s(u)` is coprime to `2r + 1`, and `P_r(T_{2s+1}(u))` is not a square,
then `P_{2sr+s+r}(u)` is not a square. -/
theorem not_isSquare_P_comp_T_odd_eval_right {s r : ℕ} {u : ℤ} (hu : 1 ≤ u)
    (hcop : IsCoprime ((P ℤ s).eval u) (2 * (r : ℤ) + 1))
    (hnot : ¬ IsSquare ((P ℤ r).eval ((T ℤ (2 * (s : ℤ) + 1)).eval u))) :
    ¬ IsSquare ((P ℤ (2 * (s : ℤ) * (r : ℤ) + (s : ℤ) + (r : ℤ))).eval u) := by
  intro hsq
  have hcomp := congr_arg (fun p : ℤ[X] => p.eval u) (P_comp_T_odd_int r s)
  simp only [eval_mul, eval_comp] at hcomp
  rw [show 2 * (s : ℤ) * (r : ℤ) + (s : ℤ) + (r : ℤ) =
    2 * (r : ℤ) * (s : ℤ) + (r : ℤ) + (s : ℤ) by ring, hcomp] at hsq
  have hT : 1 ≤ (T ℤ (2 * (s : ℤ) + 1)).eval u := one_le_T_eval _ hu
  have hpos : 0 ≤ (P ℤ r).eval ((T ℤ (2 * (s : ℤ) + 1)).eval u) := by
    linarith [one_le_P_eval r hT]
  exact hnot (isSquare_of_isSquare_mul_right hpos
    (isCoprime_P_eval_P_comp_T_odd_eval_of_isCoprime hcop) hsq)

/-- Universal polynomial identity in `ℤ[X]`:
`P_{4k+1}(X) + 1 = 2 * X * Phi_k(X) * P_{2k}(X)`. -/
theorem P_four_mul_add_one_add_one_int (k : ℕ) :
    P ℤ (4 * (k : ℤ) + 1) + 1 = 2 * X * Phi ℤ k * P ℤ (2 * (k : ℤ)) := by
  have h1 := P_two_mul_add_one_add_one_int (2 * (k : ℤ))
  have h2 := X_mul_Phi ℤ k
  rw [show 2 * (2 * (k : ℤ)) + 1 = 4 * (k : ℤ) + 1 by ring] at h1
  linear_combination h1 - 2 * P ℤ (2 * (k : ℤ)) * h2

/-- Universal polynomial identity in `ℤ[X]`:
`M_{4k+2}(X) + 1 = 2 * X * Phi_k(X) * M_{2k+1}(X)`. -/
theorem M_four_mul_add_two_add_one_int (k : ℕ) :
    M ℤ (4 * (k : ℤ) + 2) + 1 = 2 * X * Phi ℤ k * M ℤ (2 * (k : ℤ) + 1) := by
  have h1 := M_two_mul_add_one_int (2 * (k : ℤ) + 1)
  have h2 := X_mul_Phi ℤ k
  rw [show 2 * (2 * (k : ℤ) + 1) = 4 * (k : ℤ) + 2 by ring] at h1
  linear_combination h1 - 2 * M ℤ (2 * (k : ℤ) + 1) * h2

/-- Universal polynomial identity in `ℤ[X]`:
`P_{4k+2}(X) + 1 = 2 * X * Phi_k(X) * P_{2k+1}(X)`. -/
theorem P_four_mul_add_two_add_one_int (k : ℕ) :
    P ℤ (4 * (k : ℤ) + 2) + 1 = 2 * X * Phi ℤ k * P ℤ (2 * (k : ℤ) + 1) := by
  have h1 := P_two_mul_add_one_int (2 * (k : ℤ) + 1)
  have h2 := X_mul_Phi ℤ k
  rw [show 2 * (2 * (k : ℤ) + 1) = 4 * (k : ℤ) + 2 by ring] at h1
  linear_combination h1 - 2 * P ℤ (2 * (k : ℤ) + 1) * h2

/-- For ALL `k : ℕ` and ALL even `u : ℤ` (`2 ∣ u`), `P_{4k+1}(u) ≡ 3 (mod 4)` and hence
`P_{4k+1}(u)` is never a square. -/
theorem not_isSquare_P_four_mul_add_one_eval_of_two_dvd (k : ℕ) {u : ℤ}
    (hu : (2 : ℤ) ∣ u) :
    ¬ IsSquare ((P ℤ (4 * (k : ℤ) + 1)).eval u) := by
  rcases hu with ⟨m, rfl⟩
  have h := congr_arg (fun p : ℤ[X] => p.eval (2 * m)) (P_four_mul_add_one_add_one_int k)
  simp only [eval_add, eval_one, eval_mul, eval_ofNat, eval_X] at h
  have hrew : (P ℤ (4 * (k : ℤ) + 1)).eval (2 * m) =
      4 * (m * (Phi ℤ k).eval (2 * m) * (P ℤ (2 * (k : ℤ))).eval (2 * m)) - 1 := by
    linear_combination h
  rw [hrew]
  exact not_isSquare_four_mul_sub_one _

/-- For ALL `k : ℕ` and ALL even `u : ℤ` (`2 ∣ u`), `M_{4k+2}(u) ≡ 3 (mod 4)` and hence
`M_{4k+2}(u)` is never a square. -/
theorem not_isSquare_M_four_mul_add_two_eval_of_two_dvd (k : ℕ) {u : ℤ}
    (hu : (2 : ℤ) ∣ u) :
    ¬ IsSquare ((M ℤ (4 * (k : ℤ) + 2)).eval u) := by
  rcases hu with ⟨m, rfl⟩
  have h := congr_arg (fun p : ℤ[X] => p.eval (2 * m)) (M_four_mul_add_two_add_one_int k)
  simp only [eval_add, eval_one, eval_mul, eval_ofNat, eval_X] at h
  have hrew : (M ℤ (4 * (k : ℤ) + 2)).eval (2 * m) =
      4 * (m * (Phi ℤ k).eval (2 * m) * (M ℤ (2 * (k : ℤ) + 1)).eval (2 * m)) - 1 := by
    linear_combination h
  rw [hrew]
  exact not_isSquare_four_mul_sub_one _

/-- For ALL `k : ℕ` and ALL even `u : ℤ` (`2 ∣ u`), `P_{4k+2}(u) ≡ 3 (mod 4)` and hence
`P_{4k+2}(u)` is never a square. -/
theorem not_isSquare_P_four_mul_add_two_eval_of_two_dvd (k : ℕ) {u : ℤ}
    (hu : (2 : ℤ) ∣ u) :
    ¬ IsSquare ((P ℤ (4 * (k : ℤ) + 2)).eval u) := by
  rcases hu with ⟨m, rfl⟩
  have h := congr_arg (fun p : ℤ[X] => p.eval (2 * m)) (P_four_mul_add_two_add_one_int k)
  simp only [eval_add, eval_one, eval_mul, eval_ofNat, eval_X] at h
  have hrew : (P ℤ (4 * (k : ℤ) + 2)).eval (2 * m) =
      4 * (m * (Phi ℤ k).eval (2 * m) * (P ℤ (2 * (k : ℤ) + 1)).eval (2 * m)) - 1 := by
    linear_combination h
  rw [hrew]
  exact not_isSquare_four_mul_sub_one _

/-- For ALL `k : ℕ` and ALL even `u ≥ 1` (`2 ∣ u`), `U_{8k+4}(u)` is never a square. -/
theorem not_isSquare_U_eight_mul_add_four_eval_of_two_dvd (k : ℕ) {u : ℤ}
    (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u) :
    ¬ IsSquare ((U ℤ (8 * (k : ℤ) + 4)).eval u) := by
  have hnotM : ¬ IsSquare ((M ℤ (4 * k + 2 : ℕ)).eval u) := by
    have h := not_isSquare_M_four_mul_add_two_eval_of_two_dvd k heven
    rwa [show 4 * (k : ℤ) + 2 = ((4 * k + 2 : ℕ) : ℤ) by push_cast; ring] at h
  have h := not_isSquare_U_two_mul_eval_of_not_isSquare_M_eval (4 * k + 2) hu hnotM
  rwa [show 2 * ((4 * k + 2 : ℕ) : ℤ) = 8 * (k : ℤ) + 4 by push_cast; ring] at h

/-- For ANY `n : ℕ` with `n % 4 ≠ 0` and ANY even `u ≥ 1` (`2 ∣ u`), `U_{2n}(u)` is never a square. -/
theorem not_isSquare_U_two_mul_eval_of_two_dvd_of_mod_four_ne_zero {n : ℕ}
    (hn : n % 4 ≠ 0) {u : ℤ} (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u) :
    ¬ IsSquare ((U ℤ (2 * (n : ℤ))).eval u) := by
  have hmod : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h1 | h2 | h3
  · have hk : ∃ k : ℕ, n = 4 * k + 1 := ⟨n / 4, by omega⟩
    rcases hk with ⟨k, rfl⟩
    have h := not_isSquare_U_four_mul_add_two_eval (2 * k) u
    rwa [show 4 * ((2 * k : ℕ) : ℤ) + 2 = 2 * ((4 * k + 1 : ℕ) : ℤ) by push_cast; ring] at h
  · have hk : ∃ k : ℕ, n = 4 * k + 2 := ⟨n / 4, by omega⟩
    rcases hk with ⟨k, rfl⟩
    have h := not_isSquare_U_eight_mul_add_four_eval_of_two_dvd k hu heven
    rwa [show 8 * (k : ℤ) + 4 = 2 * ((4 * k + 2 : ℕ) : ℤ) by push_cast; ring] at h
  · have hk : ∃ k : ℕ, n = 4 * k + 3 := ⟨n / 4, by omega⟩
    rcases hk with ⟨k, rfl⟩
    have h := not_isSquare_U_four_mul_add_two_eval (2 * k + 1) u
    rwa [show 4 * ((2 * k + 1 : ℕ) : ℤ) + 2 = 2 * ((4 * k + 3 : ℕ) : ℤ) by push_cast; ring] at h

/-- Universal Prime `p ≡ 5 (mod 8)` Non-Squareness Theorem for `M` at even `u`:
If `r = 4k + 2` has `2r + 1 = 8k + 5` prime (e.g. `p = 5, 13, 29, 37, 53, 61, ...`),
then for ALL `s : ℕ` and ALL even `u ≥ 1` (`2 ∣ u`), `M_{2sr+s+r}(u)` is never a square. -/
theorem not_isSquare_M_comp_T_odd_eval_of_prime_eight_mul_add_five {k : ℕ}
    (hp : Nat.Prime (2 * (4 * k + 2) + 1)) (s : ℕ) {u : ℤ}
    (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u) :
    ¬ IsSquare ((M ℤ (2 * (s : ℤ) * (4 * (k : ℤ) + 2) + (s : ℤ) + (4 * (k : ℤ) + 2))).eval u) := by
  set r : ℕ := 4 * k + 2
  have hr_cast : (r : ℤ) = 4 * (k : ℤ) + 2 := by dsimp [r]
  rw [← hr_cast]
  set v := (T ℤ (2 * (s : ℤ) + 1)).eval u
  have hv_even : (2 : ℤ) ∣ v := by
    dsimp [v]
    rw [T_odd_eval_eq_mul_Phi_eval]
    exact dvd_mul_of_dvd_left heven _
  have hnot_v : ¬ IsSquare ((M ℤ r).eval v) := by
    rw [hr_cast]
    exact not_isSquare_M_four_mul_add_two_eval_of_two_dvd k hv_even
  by_cases hdvd : ((2 * r + 1 : ℕ) : ℤ) ∣ (M ℤ s).eval u
  · rcases hdvd with ⟨a, ha⟩
    set p : ℤ := 2 * (r : ℤ) + 1
    have hp_cast : ((2 * r + 1 : ℕ) : ℤ) = p := by push_cast; ring
    rw [hp_cast] at ha
    have hsub : v - 1 ∣ (M ℤ r).eval v - (M ℤ r).eval 1 := sub_dvd_eval_sub v 1 (M ℤ r)
    rw [M_eval_one, T_odd_eval_sub_one s u, ha] at hsub
    rcases hsub with ⟨q, hq⟩
    set b : ℤ := (u - 1) * p * a ^ 2 * q + 1
    have hM_v : (M ℤ r).eval v = p * b := by
      dsimp [b, p] at hq ⊢
      linear_combination hq
    have hcomp := congr_arg (fun pol : ℤ[X] => pol.eval u) (M_comp_T_odd_int r s)
    simp only [eval_mul, eval_comp] at hcomp
    have hprod : (M ℤ (2 * (s : ℤ) * (r : ℤ) + (s : ℤ) + (r : ℤ))).eval u = p ^ 2 * (a * b) := by
      rw [show 2 * (s : ℤ) * (r : ℤ) + (s : ℤ) + (r : ℤ) =
        2 * (r : ℤ) * (s : ℤ) + (r : ℤ) + (s : ℤ) by ring, hcomp, ha, hM_v]
      ring
    rcases hv_even with ⟨mv, hmv⟩
    have hmod_v := congr_arg (fun pol : ℤ[X] => pol.eval v) (M_four_mul_add_two_add_one_int k)
    simp only [eval_add, eval_one, eval_mul, eval_ofNat, eval_X, ← hr_cast] at hmod_v
    set c_v := mv * (Phi ℤ k).eval v * (M ℤ (2 * (k : ℤ) + 1)).eval v
    have hpb_mod : p * b = 4 * c_v - 1 := by
      dsimp [c_v]
      linear_combination -hM_v + hmod_v +
        2 * (Phi ℤ k).eval v * (M ℤ (2 * (k : ℤ) + 1)).eval v * hmv
    have hp_val : p = 8 * (k : ℤ) + 5 := by dsimp [p]; rw [hr_cast]; ring
    have hb_mod : b = 4 * (c_v - 2 * (k : ℤ) * b - b) - 1 := by
      calc b = (8 * (k : ℤ) + 5) * b - 8 * (k : ℤ) * b - 4 * b := by ring
        _ = p * b - 8 * (k : ℤ) * b - 4 * b := by rw [← hp_val]
        _ = 4 * c_v - 1 - 8 * (k : ℤ) * b - 4 * b := by rw [hpb_mod]
        _ = 4 * (c_v - 2 * (k : ℤ) * b - b) - 1 := by ring
    have hnot_b : ¬ IsSquare b := by
      rw [hb_mod]
      exact not_isSquare_four_mul_sub_one _
    have hT_pos : 1 ≤ v := one_le_T_eval _ hu
    have hM_v_pos : 1 ≤ (M ℤ r).eval v := one_le_M_eval r hT_pos
    have hp_pos : 0 < p := by positivity
    have hb_pos : 0 ≤ b := by nlinarith
    have hcop_ab : IsCoprime a b :=
      ⟨-(u - 1) * p * a * q, 1, by dsimp [b]; ring⟩
    intro hsq
    rw [hprod] at hsq
    have hsq_ab := isSquare_of_mul_sq_eq_sq (by linarith : p ≠ 0) hsq
    exact hnot_b (isSquare_of_isSquare_mul_right hb_pos hcop_ab hsq_ab)
  · have hcop_nat := (isCoprime_prime_of_not_dvd hp hdvd).symm
    have hcop : IsCoprime ((M ℤ s).eval u) (2 * (r : ℤ) + 1) := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcop_nat
    exact not_isSquare_M_comp_T_odd_eval_right hu hcop hnot_v

/-- Universal Prime `p ≡ 5 (mod 8)` Non-Squareness Theorem for `P` at even `u`:
If `r = 4k + 2` has `2r + 1 = 8k + 5` prime (e.g. `p = 5, 13, 29, 37, 53, 61, ...`),
then for ALL `s : ℕ` and ALL even `u ≥ 1` (`2 ∣ u`), `P_{2sr+s+r}(u)` is never a square. -/
theorem not_isSquare_P_comp_T_odd_eval_of_prime_eight_mul_add_five {k : ℕ}
    (hp : Nat.Prime (2 * (4 * k + 2) + 1)) (s : ℕ) {u : ℤ}
    (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u) :
    ¬ IsSquare ((P ℤ (2 * (s : ℤ) * (4 * (k : ℤ) + 2) + (s : ℤ) + (4 * (k : ℤ) + 2))).eval u) := by
  set r : ℕ := 4 * k + 2
  have hr_cast : (r : ℤ) = 4 * (k : ℤ) + 2 := by dsimp [r]
  rw [← hr_cast]
  set v := (T ℤ (2 * (s : ℤ) + 1)).eval u
  have hv_even : (2 : ℤ) ∣ v := by
    dsimp [v]
    rw [T_odd_eval_eq_mul_Phi_eval]
    exact dvd_mul_of_dvd_left heven _
  have hnot_v : ¬ IsSquare ((P ℤ r).eval v) := by
    rw [hr_cast]
    exact not_isSquare_P_four_mul_add_two_eval_of_two_dvd k hv_even
  by_cases hdvd : ((2 * r + 1 : ℕ) : ℤ) ∣ (P ℤ s).eval u
  · rcases hdvd with ⟨a, ha⟩
    set p : ℤ := 2 * (r : ℤ) + 1
    have hp_cast : ((2 * r + 1 : ℕ) : ℤ) = p := by push_cast; ring
    rw [hp_cast] at ha
    have hsub : v - (-1) ∣ (P ℤ r).eval v - (P ℤ r).eval (-1) := sub_dvd_eval_sub v (-1) (P ℤ r)
    have hneg : (r : ℤ).negOnePow = 1 := negOnePow_four_mul_add_two k
    rw [sub_neg_eq_add, P_eval_neg_one, hneg] at hsub
    push_cast at hsub
    rw [one_mul, T_odd_eval_add_one s u, ha] at hsub
    rcases hsub with ⟨q, hq⟩
    set b : ℤ := (u + 1) * p * a ^ 2 * q + 1
    have hP_v : (P ℤ r).eval v = p * b := by
      dsimp [b, p] at hq ⊢
      linear_combination hq
    have hcomp := congr_arg (fun pol : ℤ[X] => pol.eval u) (P_comp_T_odd_int r s)
    simp only [eval_mul, eval_comp] at hcomp
    have hprod : (P ℤ (2 * (s : ℤ) * (r : ℤ) + (s : ℤ) + (r : ℤ))).eval u = p ^ 2 * (a * b) := by
      rw [show 2 * (s : ℤ) * (r : ℤ) + (s : ℤ) + (r : ℤ) =
        2 * (r : ℤ) * (s : ℤ) + (r : ℤ) + (s : ℤ) by ring, hcomp, ha, hP_v]
      ring
    rcases hv_even with ⟨mv, hmv⟩
    have hmod_v := congr_arg (fun pol : ℤ[X] => pol.eval v) (P_four_mul_add_two_add_one_int k)
    simp only [eval_add, eval_one, eval_mul, eval_ofNat, eval_X, ← hr_cast] at hmod_v
    set c_v := mv * (Phi ℤ k).eval v * (P ℤ (2 * (k : ℤ) + 1)).eval v
    have hpb_mod : p * b = 4 * c_v - 1 := by
      dsimp [c_v]
      linear_combination -hP_v + hmod_v +
        2 * (Phi ℤ k).eval v * (P ℤ (2 * (k : ℤ) + 1)).eval v * hmv
    have hp_val : p = 8 * (k : ℤ) + 5 := by dsimp [p]; rw [hr_cast]; ring
    have hb_mod : b = 4 * (c_v - 2 * (k : ℤ) * b - b) - 1 := by
      calc b = (8 * (k : ℤ) + 5) * b - 8 * (k : ℤ) * b - 4 * b := by ring
        _ = p * b - 8 * (k : ℤ) * b - 4 * b := by rw [← hp_val]
        _ = 4 * c_v - 1 - 8 * (k : ℤ) * b - 4 * b := by rw [hpb_mod]
        _ = 4 * (c_v - 2 * (k : ℤ) * b - b) - 1 := by ring
    have hnot_b : ¬ IsSquare b := by
      rw [hb_mod]
      exact not_isSquare_four_mul_sub_one _
    have hT_pos : 1 ≤ v := one_le_T_eval _ hu
    have hP_v_pos : 1 ≤ (P ℤ r).eval v := one_le_P_eval r hT_pos
    have hp_pos : 0 < p := by positivity
    have hb_pos : 0 ≤ b := by nlinarith
    have hcop_ab : IsCoprime a b :=
      ⟨-(u + 1) * p * a * q, 1, by dsimp [b]; ring⟩
    intro hsq
    rw [hprod] at hsq
    have hsq_ab := isSquare_of_mul_sq_eq_sq (by linarith : p ≠ 0) hsq
    exact hnot_b (isSquare_of_isSquare_mul_right hb_pos hcop_ab hsq_ab)
  · have hcop_nat := (isCoprime_prime_of_not_dvd hp hdvd).symm
    have hcop : IsCoprime ((P ℤ s).eval u) (2 * (r : ℤ) + 1) := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcop_nat
    exact not_isSquare_P_comp_T_odd_eval_right hu hcop hnot_v

/-- For ALL `s : ℕ` and ALL even `u ≥ 1` (`2 ∣ u`), `M_{5s+2}(u)` is never a square. -/
theorem not_isSquare_M_five_mul_add_two_eval_of_two_dvd (s : ℕ) {u : ℤ}
    (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u) :
    ¬ IsSquare ((M ℤ (5 * (s : ℤ) + 2)).eval u) := by
  have h := not_isSquare_M_comp_T_odd_eval_of_prime_eight_mul_add_five (k := 0)
    (by decide) s hu heven
  rwa [show 2 * (s : ℤ) * (4 * ((0 : ℕ) : ℤ) + 2) + (s : ℤ) + (4 * ((0 : ℕ) : ℤ) + 2) =
    5 * (s : ℤ) + 2 by push_cast; ring] at h

/-- For ALL `s : ℕ` and ALL even `u ≥ 1` (`2 ∣ u`), `P_{5s+2}(u)` is never a square. -/
theorem not_isSquare_P_five_mul_add_two_eval_of_two_dvd (s : ℕ) {u : ℤ}
    (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u) :
    ¬ IsSquare ((P ℤ (5 * (s : ℤ) + 2)).eval u) := by
  have h := not_isSquare_P_comp_T_odd_eval_of_prime_eight_mul_add_five (k := 0)
    (by decide) s hu heven
  rwa [show 2 * (s : ℤ) * (4 * ((0 : ℕ) : ℤ) + 2) + (s : ℤ) + (4 * ((0 : ℕ) : ℤ) + 2) =
    5 * (s : ℤ) + 2 by push_cast; ring] at h

/-- For ALL `s : ℕ` and ALL even `u ≥ 1` (`2 ∣ u`), `U_{10s+4}(u)` is never a square. -/
theorem not_isSquare_U_ten_mul_add_four_eval_of_two_dvd (s : ℕ) {u : ℤ}
    (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u) :
    ¬ IsSquare ((U ℤ (10 * (s : ℤ) + 4)).eval u) := by
  have hnotM : ¬ IsSquare ((M ℤ (5 * s + 2 : ℕ)).eval u) := by
    have h := not_isSquare_M_five_mul_add_two_eval_of_two_dvd s hu heven
    rwa [show 5 * (s : ℤ) + 2 = ((5 * s + 2 : ℕ) : ℤ) by push_cast; ring] at h
  have h := not_isSquare_U_two_mul_eval_of_not_isSquare_M_eval (5 * s + 2) hu hnotM
  rwa [show 2 * ((5 * s + 2 : ℕ) : ℤ) = 10 * (s : ℤ) + 4 by push_cast; ring] at h

private lemma zmod3_not_isSquare_neg_one : ∀ r : ZMod 3, r * r ≠ -1 := by decide

/-- An integer of the form `3k - 1` is never a square. -/
theorem not_isSquare_three_mul_sub_one (k : ℤ) : ¬ IsSquare (3 * k - 1) := by
  rintro ⟨r, hr⟩
  have hmod := congr_arg (Int.cast : ℤ → ZMod 3) hr
  push_cast at hmod
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [h3, zero_mul, zero_sub] at hmod
  exact zmod3_not_isSquare_neg_one (r : ZMod 3) hmod.symm

/-- For ALL `s : ℕ` and ALL even `u ≥ 1` (`2 ∣ u`), `P_{3s+1}(u)` is never a square. -/
theorem not_isSquare_P_three_mul_add_one_eval_of_two_dvd (s : ℕ) {u : ℤ}
    (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u) :
    ¬ IsSquare ((P ℤ (3 * (s : ℤ) + 1)).eval u) := by
  set v := (T ℤ (2 * (s : ℤ) + 1)).eval u
  have hv_even : (2 : ℤ) ∣ v := by
    dsimp [v]
    rw [T_odd_eval_eq_mul_Phi_eval]
    exact dvd_mul_of_dvd_left heven _
  have hnot_v : ¬ IsSquare ((P ℤ (1 : ℕ)).eval v) := by
    have h := not_isSquare_P_four_mul_add_one_eval_of_two_dvd 0 hv_even
    simpa using h
  by_cases hdvd : (3 : ℤ) ∣ (P ℤ s).eval u
  · rcases hdvd with ⟨a, ha⟩
    set b : ℤ := 3 * (2 * (u + 1) * a ^ 2) - 1
    have hP_v : (P ℤ (1 : ℕ)).eval v = 3 * b := by
      have hv1 : v + 1 = (u + 1) * ((P ℤ s).eval u) ^ 2 := T_odd_eval_add_one s u
      have hP1 : (P ℤ (1 : ℕ)).eval v = 2 * (v + 1) - 3 := by simp [P]; ring
      rw [hP1, hv1, ha]
      dsimp [b]
      ring
    have hcomp := congr_arg (fun pol : ℤ[X] => pol.eval u) (P_three_mul_add_one_int s)
    simp only [eval_mul, eval_sub, eval_ofNat, eval_one] at hcomp
    have hP1_v : 2 * v - 1 = (P ℤ (1 : ℕ)).eval v := by simp [P]
    rw [hP1_v, ha, hP_v] at hcomp
    have hprod : (P ℤ (3 * (s : ℤ) + 1)).eval u = (3 : ℤ) ^ 2 * (a * b) := by
      linear_combination hcomp
    have hT_pos : 1 ≤ v := one_le_T_eval _ hu
    have hP_v_pos : 1 ≤ (P ℤ (1 : ℕ)).eval v := one_le_P_eval 1 hT_pos
    have hb_pos : 0 ≤ b := by linarith
    have hcop_ab : IsCoprime a b :=
      ⟨6 * (u + 1) * a, -1, by dsimp [b]; ring⟩
    have hnot_b : ¬ IsSquare b := not_isSquare_three_mul_sub_one (2 * (u + 1) * a ^ 2)
    intro hsq
    rw [hprod] at hsq
    have hsq_ab := isSquare_of_mul_sq_eq_sq (by decide : (3 : ℤ) ≠ 0) hsq
    exact hnot_b (isSquare_of_isSquare_mul_right hb_pos hcop_ab hsq_ab)
  · have hcop_nat := (isCoprime_prime_of_not_dvd (by decide : Nat.Prime 3) hdvd).symm
    have hcop : IsCoprime ((P ℤ s).eval u) (2 * ((1 : ℕ) : ℤ) + 1) := by
      simpa using hcop_nat
    have h := not_isSquare_P_comp_T_odd_eval_right (s := s) (r := 1) hu hcop hnot_v
    rwa [show 2 * (s : ℤ) * ((1 : ℕ) : ℤ) + (s : ℤ) + ((1 : ℕ) : ℤ) =
      3 * (s : ℤ) + 1 by push_cast; ring] at h

/-- For ALL `s : ℕ` and ALL even `u ≥ 1` (`2 ∣ u`), `U_{6s+2}(u)` is never a square. -/
theorem not_isSquare_U_six_mul_add_two_eval_of_two_dvd (s : ℕ) {u : ℤ}
    (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u) :
    ¬ IsSquare ((U ℤ (6 * (s : ℤ) + 2)).eval u) := by
  have hnotP : ¬ IsSquare ((P ℤ (3 * s + 1 : ℕ)).eval u) := by
    have h := not_isSquare_P_three_mul_add_one_eval_of_two_dvd s hu heven
    rwa [show 3 * (s : ℤ) + 1 = ((3 * s + 1 : ℕ) : ℤ) by push_cast; ring] at h
  have h := not_isSquare_U_two_mul_eval_of_not_isSquare_P_eval (3 * s + 1) hu hnotP
  rwa [show 2 * ((3 * s + 1 : ℕ) : ℤ) = 6 * (s : ℤ) + 2 by push_cast; ring] at h

/-- For ALL `s : ℕ` and ALL `u ≥ 1` with `3 ∣ u + 1` (e.g. `u = 2, 5, 8, ...`),
`M_{3s+1}(u)` is never a square. -/
theorem not_isSquare_M_three_mul_add_one_eval_of_three_dvd_add_one (s : ℕ) {u : ℤ}
    (hu : 1 ≤ u) (hu3 : (3 : ℤ) ∣ u + 1) :
    ¬ IsSquare ((M ℤ (3 * (s : ℤ) + 1)).eval u) := by
  rcases hu3 with ⟨m, hm⟩
  set v := (T ℤ (2 * (s : ℤ) + 1)).eval u
  have hv1 : v + 1 = (u + 1) * ((P ℤ s).eval u) ^ 2 := T_odd_eval_add_one s u
  have hM1 : (M ℤ (1 : ℕ)).eval v = 3 * (2 * m * ((P ℤ s).eval u) ^ 2) - 1 := by
    have h : (M ℤ (1 : ℕ)).eval v = 2 * (v + 1) - 1 := by simp [M]; ring
    rw [h, hv1, hm]
    ring
  have hnot_v : ¬ IsSquare ((M ℤ (1 : ℕ)).eval v) := by
    rw [hM1]
    exact not_isSquare_three_mul_sub_one _
  have hndvd : ¬ (3 : ℤ) ∣ (M ℤ s).eval u := by
    rintro ⟨a, ha⟩
    have hv_sub : v - 1 = (u - 1) * ((M ℤ s).eval u) ^ 2 := T_odd_eval_sub_one s u
    have hdiff : (v + 1) - (v - 1) = 2 := by ring
    rw [hv1, hv_sub, hm, ha] at hdiff
    have h3_dvd : (3 : ℤ) ∣ 2 := by
      refine ⟨m * ((P ℤ s).eval u) ^ 2 - (u - 1) * (3 * a ^ 2), ?_⟩
      linear_combination -hdiff
    omega
  have hcop_nat := (isCoprime_prime_of_not_dvd (by decide : Nat.Prime 3) hndvd).symm
  have hcop : IsCoprime ((M ℤ s).eval u) (2 * ((1 : ℕ) : ℤ) + 1) := by
    simpa using hcop_nat
  have h := not_isSquare_M_comp_T_odd_eval_right (s := s) (r := 1) hu hcop hnot_v
  rwa [show 2 * (s : ℤ) * ((1 : ℕ) : ℤ) + (s : ℤ) + ((1 : ℕ) : ℤ) =
    3 * (s : ℤ) + 1 by push_cast; ring] at h

/-- For ALL `s : ℕ` and ALL `u ≥ 1` with `3 ∣ u + 1`, `U_{6s+2}(u)` is never a square. -/
theorem not_isSquare_U_six_mul_add_two_eval_of_three_dvd_add_one (s : ℕ) {u : ℤ}
    (hu : 1 ≤ u) (hu3 : (3 : ℤ) ∣ u + 1) :
    ¬ IsSquare ((U ℤ (6 * (s : ℤ) + 2)).eval u) := by
  have hnotM : ¬ IsSquare ((M ℤ (3 * s + 1 : ℕ)).eval u) := by
    have h := not_isSquare_M_three_mul_add_one_eval_of_three_dvd_add_one s hu hu3
    rwa [show 3 * (s : ℤ) + 1 = ((3 * s + 1 : ℕ) : ℤ) by push_cast; ring] at h
  have h := not_isSquare_U_two_mul_eval_of_not_isSquare_M_eval (3 * s + 1) hu hnotM
  rwa [show 2 * ((3 * s + 1 : ℕ) : ℤ) = 6 * (s : ℤ) + 2 by push_cast; ring] at h

/-- For ALL `s : ℕ` and ALL `u ≥ 1` with `3 ∣ u` (even or odd `u`),
`P_{3s+1}(u)` is never a square. -/
theorem not_isSquare_P_three_mul_add_one_eval_of_three_dvd (s : ℕ) {u : ℤ}
    (hu : 1 ≤ u) (hu3 : (3 : ℤ) ∣ u) :
    ¬ IsSquare ((P ℤ (3 * (s : ℤ) + 1)).eval u) := by
  set v := (T ℤ (2 * (s : ℤ) + 1)).eval u
  have hv3 : (3 : ℤ) ∣ v := by
    dsimp [v]
    rw [T_odd_eval_eq_mul_Phi_eval]
    exact dvd_mul_of_dvd_left hu3 _
  rcases hv3 with ⟨m, hm⟩
  have hP1 : (P ℤ (1 : ℕ)).eval v = 3 * (2 * m) - 1 := by
    have h : (P ℤ (1 : ℕ)).eval v = 2 * v - 1 := by simp [P]
    rw [h, hm]; ring
  have hnot_v : ¬ IsSquare ((P ℤ (1 : ℕ)).eval v) := by
    rw [hP1]
    exact not_isSquare_three_mul_sub_one _
  have hndvd : ¬ (3 : ℤ) ∣ (P ℤ s).eval u := by
    rintro ⟨a, ha⟩
    have hv1 : v + 1 = (u + 1) * ((P ℤ s).eval u) ^ 2 := T_odd_eval_add_one s u
    rw [hm, ha] at hv1
    have h3_dvd : (3 : ℤ) ∣ 1 := by
      refine ⟨(u + 1) * (3 * a ^ 2) - m, ?_⟩
      linear_combination hv1
    omega
  have hcop_nat := (isCoprime_prime_of_not_dvd (by decide : Nat.Prime 3) hndvd).symm
  have hcop : IsCoprime ((P ℤ s).eval u) (2 * ((1 : ℕ) : ℤ) + 1) := by
    simpa using hcop_nat
  have h := not_isSquare_P_comp_T_odd_eval_right (s := s) (r := 1) hu hcop hnot_v
  rwa [show 2 * (s : ℤ) * ((1 : ℕ) : ℤ) + (s : ℤ) + ((1 : ℕ) : ℤ) =
    3 * (s : ℤ) + 1 by push_cast; ring] at h

/-- For ALL `s : ℕ` and ALL `u ≥ 1` with `3 ∣ u`, `U_{6s+2}(u)` is never a square. -/
theorem not_isSquare_U_six_mul_add_two_eval_of_three_dvd (s : ℕ) {u : ℤ}
    (hu : 1 ≤ u) (hu3 : (3 : ℤ) ∣ u) :
    ¬ IsSquare ((U ℤ (6 * (s : ℤ) + 2)).eval u) := by
  have hnotP : ¬ IsSquare ((P ℤ (3 * s + 1 : ℕ)).eval u) := by
    have h := not_isSquare_P_three_mul_add_one_eval_of_three_dvd s hu hu3
    rwa [show 3 * (s : ℤ) + 1 = ((3 * s + 1 : ℕ) : ℤ) by push_cast; ring] at h
  have h := not_isSquare_U_two_mul_eval_of_not_isSquare_P_eval (3 * s + 1) hu hnotP
  rwa [show 2 * ((3 * s + 1 : ℕ) : ℤ) = 6 * (s : ℤ) + 2 by push_cast; ring] at h

/-- For ALL `s : ℕ` and ALL `u ≥ 1` with `¬ 5 ∣ M_s(u)`, `M_{5s+2}(u)` is never a square. -/
theorem not_isSquare_M_five_mul_add_two_eval_of_not_five_dvd_M (s : ℕ) {u : ℤ}
    (hu : 1 ≤ u) (hndvd : ¬ (5 : ℤ) ∣ (M ℤ s).eval u) :
    ¬ IsSquare ((M ℤ (5 * (s : ℤ) + 2)).eval u) := by
  have hcop_nat := (isCoprime_prime_of_not_dvd (by decide : Nat.Prime 5) hndvd).symm
  have hcop : IsCoprime ((M ℤ s).eval u) (2 * ((2 : ℕ) : ℤ) + 1) := by
    simpa using hcop_nat
  have hnot_v : ¬ IsSquare ((M ℤ (2 : ℕ)).eval ((T ℤ (2 * (s : ℤ) + 1)).eval u)) := by
    simpa using not_isSquare_M_two_eval (one_le_T_eval _ hu)
  have h := not_isSquare_M_comp_T_odd_eval_right (s := s) (r := 2) hu hcop hnot_v
  rwa [show 2 * (s : ℤ) * ((2 : ℕ) : ℤ) + (s : ℤ) + ((2 : ℕ) : ℤ) =
    5 * (s : ℤ) + 2 by push_cast; ring] at h

/-- For ALL `s : ℕ` and ALL `u ≥ 2` with `¬ 5 ∣ P_s(u)`, `P_{5s+2}(u)` is never a square. -/
theorem not_isSquare_P_five_mul_add_two_eval_of_not_five_dvd_P (s : ℕ) {u : ℤ}
    (hu : 2 ≤ u) (hndvd : ¬ (5 : ℤ) ∣ (P ℤ s).eval u) :
    ¬ IsSquare ((P ℤ (5 * (s : ℤ) + 2)).eval u) := by
  have hu1 : 1 ≤ u := by linarith
  have hcop_nat := (isCoprime_prime_of_not_dvd (by decide : Nat.Prime 5) hndvd).symm
  have hcop : IsCoprime ((P ℤ s).eval u) (2 * ((2 : ℕ) : ℤ) + 1) := by
    simpa using hcop_nat
  have hnot_v : ¬ IsSquare ((P ℤ (2 : ℕ)).eval ((T ℤ (2 * (s : ℤ) + 1)).eval u)) := by
    simpa using not_isSquare_P_two_eval (le_trans hu (self_le_T_odd_eval s hu1))
  have h := not_isSquare_P_comp_T_odd_eval_right (s := s) (r := 2) hu1 hcop hnot_v
  rwa [show 2 * (s : ℤ) * ((2 : ℕ) : ℤ) + (s : ℤ) + ((2 : ℕ) : ℤ) =
    5 * (s : ℤ) + 2 by push_cast; ring] at h

/-- For ALL `s : ℕ` and ALL `u ≥ 1` with `5 ∣ u` (even or odd `u`),
`M_{5s+2}(u)` is never a square. -/
theorem not_isSquare_M_five_mul_add_two_eval_of_five_dvd (s : ℕ) {u : ℤ}
    (hu : 1 ≤ u) (hu5 : (5 : ℤ) ∣ u) :
    ¬ IsSquare ((M ℤ (5 * (s : ℤ) + 2)).eval u) := by
  refine not_isSquare_M_five_mul_add_two_eval_of_not_five_dvd_M s hu ?_
  rintro ⟨a, ha⟩
  have hv5 : (5 : ℤ) ∣ (T ℤ (2 * (s : ℤ) + 1)).eval u := by
    rw [T_odd_eval_eq_mul_Phi_eval]
    exact dvd_mul_of_dvd_left hu5 _
  rcases hv5 with ⟨m, hm⟩
  have hv_sub := T_odd_eval_sub_one s u
  rw [hm, ha] at hv_sub
  have h5_dvd : (5 : ℤ) ∣ 1 := by
    refine ⟨m - (u - 1) * (5 * a ^ 2), ?_⟩
    linear_combination -hv_sub
  omega

/-- For ALL `s : ℕ` and ALL `u ≥ 2` with `5 ∣ u` (even or odd `u`),
`P_{5s+2}(u)` is never a square. -/
theorem not_isSquare_P_five_mul_add_two_eval_of_five_dvd (s : ℕ) {u : ℤ}
    (hu : 2 ≤ u) (hu5 : (5 : ℤ) ∣ u) :
    ¬ IsSquare ((P ℤ (5 * (s : ℤ) + 2)).eval u) := by
  refine not_isSquare_P_five_mul_add_two_eval_of_not_five_dvd_P s hu ?_
  rintro ⟨a, ha⟩
  have hv5 : (5 : ℤ) ∣ (T ℤ (2 * (s : ℤ) + 1)).eval u := by
    rw [T_odd_eval_eq_mul_Phi_eval]
    exact dvd_mul_of_dvd_left hu5 _
  rcases hv5 with ⟨m, hm⟩
  have hv_add := T_odd_eval_add_one s u
  rw [hm, ha] at hv_add
  have h5_dvd : (5 : ℤ) ∣ 1 := by
    refine ⟨(u + 1) * (5 * a ^ 2) - m, ?_⟩
    linear_combination hv_add
  omega

/-- Unconditional non-squareness of `U_{10s+4}(u)`:
For ALL `s : ℕ` and ALL `u ≥ 2` (with NO parity or divisibility hypotheses on `s` or `u`),
`U_{10s+4}(u)` is NEVER a square! -/
theorem not_isSquare_U_ten_mul_add_four_eval (s : ℕ) {u : ℤ} (hu : 2 ≤ u) :
    ¬ IsSquare ((U ℤ (10 * (s : ℤ) + 4)).eval u) := by
  have hu1 : 1 ≤ u := by linarith
  by_cases hdvdM : (5 : ℤ) ∣ (M ℤ s).eval u
  · have hndvdP : ¬ (5 : ℤ) ∣ (P ℤ s).eval u := by
      intro hdvdP
      have hcop := isCoprime_M_eval_P_eval_all s s u
      have h5_dvd : (5 : ℤ) ∣ 1 := hcop.isUnit_of_dvd' hdvdM hdvdP |>.dvd
      omega
    have hnotP : ¬ IsSquare ((P ℤ (5 * s + 2 : ℕ)).eval u) := by
      have h := not_isSquare_P_five_mul_add_two_eval_of_not_five_dvd_P s hu hndvdP
      rwa [show 5 * (s : ℤ) + 2 = ((5 * s + 2 : ℕ) : ℤ) by push_cast; ring] at h
    have h := not_isSquare_U_two_mul_eval_of_not_isSquare_P_eval (5 * s + 2) hu1 hnotP
    rwa [show 2 * ((5 * s + 2 : ℕ) : ℤ) = 10 * (s : ℤ) + 4 by push_cast; ring] at h
  · have hnotM : ¬ IsSquare ((M ℤ (5 * s + 2 : ℕ)).eval u) := by
      have h := not_isSquare_M_five_mul_add_two_eval_of_not_five_dvd_M s hu1 hdvdM
      rwa [show 5 * (s : ℤ) + 2 = ((5 * s + 2 : ℕ) : ℤ) by push_cast; ring] at h
    have h := not_isSquare_U_two_mul_eval_of_not_isSquare_M_eval (5 * s + 2) hu1 hnotM
    rwa [show 2 * ((5 * s + 2 : ℕ) : ℤ) = 10 * (s : ℤ) + 4 by push_cast; ring] at h

/-- For ALL `s : ℕ`, `u ≥ 2`, and `c ≠ 0` with `2 * c * u` a square,
`c * U_{20s+9}(u)` is NEVER a square! -/
theorem not_isSquare_mul_U_twenty_mul_add_nine_eval (s : ℕ) {u c : ℤ}
    (hu : 2 ≤ u) (hc : c ≠ 0) (hcu : IsSquare (2 * c * u)) :
    ¬ IsSquare (c * (U ℤ (20 * (s : ℤ) + 9)).eval u) := by
  have hu1 : 1 ≤ u := by linarith
  have hnot : ¬ IsSquare ((U ℤ (2 * ((5 * s + 2 : ℕ) : ℤ))).eval u) := by
    have h := not_isSquare_U_ten_mul_add_four_eval s hu
    rwa [show 10 * (s : ℤ) + 4 = 2 * ((5 * s + 2 : ℕ) : ℤ) by push_cast; ring] at h
  have h := not_isSquare_mul_U_four_mul_add_one_eval_of_not_isSquare_U_two_mul_eval
    (5 * s + 2) hu1 hc hcu hnot
  rwa [show 4 * ((5 * s + 2 : ℕ) : ℤ) + 1 = 20 * (s : ℤ) + 9 by push_cast; ring] at h

/-- For ALL `s : ℕ`, `u ≥ 2`, and `c ≠ 0` with `2 * c * u` a square,
`c * U_{28s+13}(u)` is NEVER a square! -/
theorem not_isSquare_mul_U_twenty_eight_mul_add_thirteen_eval (s : ℕ) {u c : ℤ}
    (hu : 2 ≤ u) (hc : c ≠ 0) (hcu : IsSquare (2 * c * u)) :
    ¬ IsSquare (c * (U ℤ (28 * (s : ℤ) + 13)).eval u) := by
  have h := not_isSquare_mul_U_four_mul_add_one_eval_of_not_isSquare_Phi_eval
    (7 * s + 3) (by linarith) hc hcu (not_isSquare_Phi_seven_mul_add_three_eval s hu)
  rwa [show 4 * ((7 * s + 3 : ℕ) : ℤ) + 1 = 28 * (s : ℤ) + 13 by push_cast; ring] at h

/-- For ALL `k : ℕ`, even `u ≥ 1` (`2 ∣ u`), and `c ≠ 0` with `2 * c * u` a square,
`c * U_{16k+9}(u)` is NEVER a square! -/
theorem not_isSquare_mul_U_sixteen_mul_add_nine_eval_of_two_dvd (k : ℕ) {u c : ℤ}
    (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u) (hc : c ≠ 0) (hcu : IsSquare (2 * c * u)) :
    ¬ IsSquare (c * (U ℤ (16 * (k : ℤ) + 9)).eval u) := by
  have h := not_isSquare_mul_U_four_mul_add_one_eval_of_not_isSquare_Phi_eval
    (4 * k + 2) hu hc hcu (not_isSquare_Phi_four_mul_add_two_eval_of_two_dvd k heven)
  rwa [show 4 * ((4 * k + 2 : ℕ) : ℤ) + 1 = 16 * (k : ℤ) + 9 by push_cast; ring] at h

/-- Master Unconditional `U_{2(2sr+s+r)}(u)` Non-Squareness Lift Theorem:
For ANY `r, s : ℕ` and `u ≥ 1`, if `2r + 1` is prime and neither `M_r(T_{2s+1}(u))` nor
`P_r(T_{2s+1}(u))` is a square, then `U_{2(2sr+s+r)}(u)` is NEVER a square (with ZERO
divisibility hypotheses on `M_s(u)` or `P_s(u)`, because `gcd(M_s(u), P_s(u)) = 1` prevents
`2r + 1` from dividing both!). -/
theorem not_isSquare_U_two_mul_comp_T_odd_eval_of_prime {s r : ℕ} {u : ℤ}
    (hu : 1 ≤ u) (hp : Nat.Prime (2 * r + 1))
    (hnotM : ¬ IsSquare ((M ℤ r).eval ((T ℤ (2 * (s : ℤ) + 1)).eval u)))
    (hnotP : ¬ IsSquare ((P ℤ r).eval ((T ℤ (2 * (s : ℤ) + 1)).eval u))) :
    ¬ IsSquare ((U ℤ (2 * (2 * (s : ℤ) * (r : ℤ) + (s : ℤ) + (r : ℤ)))).eval u) := by
  set p : ℤ := ((2 * r + 1 : ℕ) : ℤ)
  have hp_gt : 1 < p := by
    have := hp.one_lt
    dsimp [p]
    exact_mod_cast this
  by_cases hdvdM : p ∣ (M ℤ s).eval u
  · have hndvdP : ¬ p ∣ (P ℤ s).eval u := by
      intro hdvdP
      have hcop := isCoprime_M_eval_P_eval_all s s u
      have hp_dvd : p ∣ 1 := hcop.isUnit_of_dvd' hdvdM hdvdP |>.dvd
      have hp_le : p ≤ 1 := Int.le_of_dvd (by decide) hp_dvd
      linarith
    have hcop_nat := (isCoprime_prime_of_not_dvd hp hndvdP).symm
    have hcop : IsCoprime ((P ℤ s).eval u) (2 * (r : ℤ) + 1) := by
      simpa [p] using hcop_nat
    have hnotP_comp : ¬ IsSquare ((P ℤ (2 * s * r + s + r : ℕ)).eval u) := by
      have h := not_isSquare_P_comp_T_odd_eval_right (s := s) (r := r) hu hcop hnotP
      rwa [show 2 * (s : ℤ) * (r : ℤ) + (s : ℤ) + (r : ℤ) =
        ((2 * s * r + s + r : ℕ) : ℤ) by push_cast; ring] at h
    have h := not_isSquare_U_two_mul_eval_of_not_isSquare_P_eval (2 * s * r + s + r) hu hnotP_comp
    rwa [show ((2 * s * r + s + r : ℕ) : ℤ) =
      2 * (s : ℤ) * (r : ℤ) + (s : ℤ) + (r : ℤ) by push_cast; ring] at h
  · have hcop_nat := (isCoprime_prime_of_not_dvd hp hdvdM).symm
    have hcop : IsCoprime ((M ℤ s).eval u) (2 * (r : ℤ) + 1) := by
      simpa [p] using hcop_nat
    have hnotM_comp : ¬ IsSquare ((M ℤ (2 * s * r + s + r : ℕ)).eval u) := by
      have h := not_isSquare_M_comp_T_odd_eval_right (s := s) (r := r) hu hcop hnotM
      rwa [show 2 * (s : ℤ) * (r : ℤ) + (s : ℤ) + (r : ℤ) =
        ((2 * s * r + s + r : ℕ) : ℤ) by push_cast; ring] at h
    have h := not_isSquare_U_two_mul_eval_of_not_isSquare_M_eval (2 * s * r + s + r) hu hnotM_comp
    rwa [show ((2 * s * r + s + r : ℕ) : ℤ) =
      2 * (s : ℤ) * (r : ℤ) + (s : ℤ) + (r : ℤ) by push_cast; ring] at h

/-- If `5 ∣ 2n + 1`, then for ALL `u ≥ 2` (even or odd `u`), `U_{2n}(u)` is NEVER a square. -/
theorem not_isSquare_U_two_mul_eval_of_five_dvd_two_mul_add_one {n : ℕ} {u : ℤ}
    (hdvd : 5 ∣ 2 * n + 1) (hu : 2 ≤ u) :
    ¬ IsSquare ((U ℤ (2 * (n : ℤ))).eval u) := by
  have hs : ∃ s : ℕ, n = 5 * s + 2 := ⟨n / 5, by omega⟩
  rcases hs with ⟨s, rfl⟩
  have h := not_isSquare_U_ten_mul_add_four_eval s hu
  rwa [show 10 * (s : ℤ) + 4 = 2 * ((5 * s + 2 : ℕ) : ℤ) by push_cast; ring] at h

/-- For ALL `s : ℕ` and ALL `u : ℤ`, `u` is coprime to `M_s(u)`. -/
theorem isCoprime_self_M_eval (s : ℕ) (u : ℤ) :
    IsCoprime u ((M ℤ s).eval u) := by
  have h1 := T_odd_eval_sub_one s u
  rw [T_odd_eval_eq_mul_Phi_eval] at h1
  refine ⟨(Phi ℤ s).eval u, -(u - 1) * (M ℤ s).eval u, ?_⟩
  linear_combination h1

/-- For ALL `s : ℕ` and ALL `u : ℤ`, `u` is coprime to `P_s(u)`. -/
theorem isCoprime_self_P_eval (s : ℕ) (u : ℤ) :
    IsCoprime u ((P ℤ s).eval u) := by
  have h1 := T_odd_eval_add_one s u
  rw [T_odd_eval_eq_mul_Phi_eval] at h1
  refine ⟨-(Phi ℤ s).eval u, (u + 1) * (P ℤ s).eval u, ?_⟩
  linear_combination -h1

/-- If `d ∣ u`, then `M_s(u)` is coprime to `d` for ALL `s : ℕ`. -/
theorem isCoprime_M_eval_of_dvd (s : ℕ) {u d : ℤ} (hd : d ∣ u) :
    IsCoprime ((M ℤ s).eval u) d := by
  rcases hd with ⟨m, rfl⟩
  rcases isCoprime_self_M_eval s (d * m) with ⟨a, b, hab⟩
  exact ⟨b, a * m, by linear_combination hab⟩

/-- If `d ∣ u`, then `P_s(u)` is coprime to `d` for ALL `s : ℕ`. -/
theorem isCoprime_P_eval_of_dvd (s : ℕ) {u d : ℤ} (hd : d ∣ u) :
    IsCoprime ((P ℤ s).eval u) d := by
  rcases hd with ⟨m, rfl⟩
  rcases isCoprime_self_P_eval s (d * m) with ⟨a, b, hab⟩
  exact ⟨b, a * m, by linear_combination hab⟩

/-- For ALL `k, s : ℕ` and ALL `u ≥ 1` with `IsCoprime (M_s(u)) (8k + 7)`
(in particular whenever `(8k + 7) ∣ u`), `M_{(8k+7)s+4k+3}(u)` is NEVER a square! -/
theorem not_isSquare_M_comp_T_odd_eval_of_four_mul_add_three (k s : ℕ) {u : ℤ}
    (hu : 1 ≤ u) (hcop : IsCoprime ((M ℤ s).eval u) (8 * (k : ℤ) + 7)) :
    ¬ IsSquare ((M ℤ ((8 * (k : ℤ) + 7) * (s : ℤ) + 4 * (k : ℤ) + 3)).eval u) := by
  have hcop' : IsCoprime ((M ℤ s).eval u) (2 * ((4 * k + 3 : ℕ) : ℤ) + 1) := by
    rwa [show 2 * ((4 * k + 3 : ℕ) : ℤ) + 1 = 8 * (k : ℤ) + 7 by push_cast; ring]
  have hnot : ¬ IsSquare ((M ℤ (4 * k + 3 : ℕ)).eval ((T ℤ (2 * (s : ℤ) + 1)).eval u)) := by
    have h := not_isSquare_M_four_mul_add_three_eval k ((T ℤ (2 * (s : ℤ) + 1)).eval u)
    rwa [show 4 * (k : ℤ) + 3 = ((4 * k + 3 : ℕ) : ℤ) by push_cast; ring] at h
  have h := not_isSquare_M_comp_T_odd_eval_right (s := s) (r := 4 * k + 3) hu hcop' hnot
  rwa [show 2 * (s : ℤ) * ((4 * k + 3 : ℕ) : ℤ) + (s : ℤ) + ((4 * k + 3 : ℕ) : ℤ) =
    (8 * (k : ℤ) + 7) * (s : ℤ) + 4 * (k : ℤ) + 3 by push_cast; ring] at h

/-- For ALL `k, s : ℕ` and ALL `u ≥ 1` with `(8k + 7) ∣ u`,
`M_{(8k+7)s+4k+3}(u)` is NEVER a square! -/
theorem not_isSquare_M_comp_T_odd_eval_of_eight_mul_add_seven_dvd (k s : ℕ) {u : ℤ}
    (hu : 1 ≤ u) (hdvd : (8 * (k : ℤ) + 7) ∣ u) :
    ¬ IsSquare ((M ℤ ((8 * (k : ℤ) + 7) * (s : ℤ) + 4 * (k : ℤ) + 3)).eval u) :=
  not_isSquare_M_comp_T_odd_eval_of_four_mul_add_three k s hu (isCoprime_M_eval_of_dvd s hdvd)

/-- For ALL `k, s : ℕ` and ALL `u ≥ 1` with `IsCoprime (M_s(u)) (8k + 7)`
(in particular whenever `(8k + 7) ∣ u`), `U_{2((8k+7)s+4k+3)}(u)` is NEVER a square! -/
theorem not_isSquare_U_two_mul_comp_T_odd_eval_of_four_mul_add_three (k s : ℕ) {u : ℤ}
    (hu : 1 ≤ u) (hcop : IsCoprime ((M ℤ s).eval u) (8 * (k : ℤ) + 7)) :
    ¬ IsSquare ((U ℤ (2 * ((8 * (k : ℤ) + 7) * (s : ℤ) + 4 * (k : ℤ) + 3))).eval u) := by
  have hnotM : ¬ IsSquare ((M ℤ ((8 * k + 7) * s + 4 * k + 3 : ℕ)).eval u) := by
    have h := not_isSquare_M_comp_T_odd_eval_of_four_mul_add_three k s hu hcop
    rwa [show (8 * (k : ℤ) + 7) * (s : ℤ) + 4 * (k : ℤ) + 3 =
      (((8 * k + 7) * s + 4 * k + 3 : ℕ) : ℤ) by push_cast; ring] at h
  have h := not_isSquare_U_two_mul_eval_of_not_isSquare_M_eval
    ((8 * k + 7) * s + 4 * k + 3) hu hnotM
  rwa [show (((8 * k + 7) * s + 4 * k + 3 : ℕ) : ℤ) =
    (8 * (k : ℤ) + 7) * (s : ℤ) + 4 * (k : ℤ) + 3 by push_cast; ring] at h

/-- For ALL `k, s : ℕ` and ALL `u ≥ 1` with `(8k + 7) ∣ u`,
`U_{2((8k+7)s+4k+3)}(u)` is NEVER a square! -/
theorem not_isSquare_U_two_mul_comp_T_odd_eval_of_eight_mul_add_seven_dvd (k s : ℕ) {u : ℤ}
    (hu : 1 ≤ u) (hdvd : (8 * (k : ℤ) + 7) ∣ u) :
    ¬ IsSquare ((U ℤ (2 * ((8 * (k : ℤ) + 7) * (s : ℤ) + 4 * (k : ℤ) + 3))).eval u) :=
  not_isSquare_U_two_mul_comp_T_odd_eval_of_four_mul_add_three k s hu
    (isCoprime_M_eval_of_dvd s hdvd)

/-- Since `4 * (u^2 - 1) ∣ Phi_s(u) - 1`, `4 * (u^2 - 1)` is coprime to `Phi_s(u)`
for ALL `s : ℕ` and ALL `u : ℤ`. -/
theorem isCoprime_four_mul_sq_sub_one_Phi_eval (s : ℕ) (u : ℤ) :
    IsCoprime (4 * (u ^ 2 - 1)) ((Phi ℤ s).eval u) := by
  rcases four_mul_sq_sub_one_dvd_Phi_eval_sub_one s u with ⟨k, hk⟩
  refine ⟨-k, 1, ?_⟩
  linear_combination hk

/-- If `d ∣ 4 * (u^2 - 1)` (in particular if `d ∣ u^2 - 1`, `d ∣ u - 1`, or `d ∣ u + 1`),
then `Phi_s(u)` is coprime to `d` for ALL `s : ℕ`. -/
theorem isCoprime_Phi_eval_of_dvd_four_mul_sq_sub_one (s : ℕ) {u d : ℤ}
    (hd : d ∣ 4 * (u ^ 2 - 1)) :
    IsCoprime ((Phi ℤ s).eval u) d := by
  rcases hd with ⟨m, hm⟩
  rcases isCoprime_four_mul_sq_sub_one_Phi_eval s u with ⟨a, b, hab⟩
  exact ⟨b, a * m, by linear_combination hab - a * hm⟩

/-- If `d ∣ u^2 - 1`, then `Phi_s(u)` is coprime to `d` for ALL `s : ℕ`. -/
theorem isCoprime_Phi_eval_of_dvd_sq_sub_one (s : ℕ) {u d : ℤ} (hd : d ∣ u ^ 2 - 1) :
    IsCoprime ((Phi ℤ s).eval u) d :=
  isCoprime_Phi_eval_of_dvd_four_mul_sq_sub_one s (dvd_mul_of_dvd_right hd 4)

/-- For ALL `k, s : ℕ` (prime or composite `8k + 3`!) and ALL even `u ≥ 1` (`2 ∣ u`)
with `(8k + 3) ∣ u^2 - 1`, `Phi_{(8k+3)s+4k+1}(u)` is NEVER a square! -/
theorem not_isSquare_Phi_comp_T_odd_eval_of_eight_mul_add_three_dvd_sq_sub_one (k s : ℕ) {u : ℤ}
    (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u) (hdvd : (8 * (k : ℤ) + 3) ∣ u ^ 2 - 1) :
    ¬ IsSquare ((Phi ℤ ((8 * k + 3) * s + 4 * k + 1)).eval u) := by
  have hcop : IsCoprime ((Phi ℤ s).eval u) (2 * ((4 * k + 1 : ℕ) : ℤ) + 1) := by
    have h := isCoprime_Phi_eval_of_dvd_sq_sub_one s hdvd
    rwa [show 2 * ((4 * k + 1 : ℕ) : ℤ) + 1 = 8 * (k : ℤ) + 3 by push_cast; ring]
  have hv_even : (2 : ℤ) ∣ (T ℤ (2 * (s : ℤ) + 1)).eval u := by
    rw [T_odd_eval_eq_mul_Phi_eval]
    exact dvd_mul_of_dvd_left heven _
  have hnot : ¬ IsSquare ((Phi ℤ (4 * k + 1)).eval ((T ℤ (2 * (s : ℤ) + 1)).eval u)) :=
    not_isSquare_Phi_four_mul_add_one_eval_of_two_dvd k hv_even
  have h := not_isSquare_Phi_comp_T_odd_eval_right (s := s) (r := 4 * k + 1) hu hcop hnot
  rwa [show 2 * s * (4 * k + 1) + s + (4 * k + 1) = (8 * k + 3) * s + 4 * k + 1 by ring] at h

/-- For ALL `k, s : ℕ` (prime or composite `8k + 5`!) and ALL even `u ≥ 1` (`2 ∣ u`)
with `(8k + 5) ∣ u^2 - 1`, `Phi_{(8k+5)s+4k+2}(u)` is NEVER a square! -/
theorem not_isSquare_Phi_comp_T_odd_eval_of_eight_mul_add_five_dvd_sq_sub_one (k s : ℕ) {u : ℤ}
    (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u) (hdvd : (8 * (k : ℤ) + 5) ∣ u ^ 2 - 1) :
    ¬ IsSquare ((Phi ℤ ((8 * k + 5) * s + 4 * k + 2)).eval u) := by
  have hcop : IsCoprime ((Phi ℤ s).eval u) (2 * ((4 * k + 2 : ℕ) : ℤ) + 1) := by
    have h := isCoprime_Phi_eval_of_dvd_sq_sub_one s hdvd
    rwa [show 2 * ((4 * k + 2 : ℕ) : ℤ) + 1 = 8 * (k : ℤ) + 5 by push_cast; ring]
  have hv_even : (2 : ℤ) ∣ (T ℤ (2 * (s : ℤ) + 1)).eval u := by
    rw [T_odd_eval_eq_mul_Phi_eval]
    exact dvd_mul_of_dvd_left heven _
  have hnot : ¬ IsSquare ((Phi ℤ (4 * k + 2)).eval ((T ℤ (2 * (s : ℤ) + 1)).eval u)) :=
    not_isSquare_Phi_four_mul_add_two_eval_of_two_dvd k hv_even
  have h := not_isSquare_Phi_comp_T_odd_eval_right (s := s) (r := 4 * k + 2) hu hcop hnot
  rwa [show 2 * s * (4 * k + 2) + s + (4 * k + 2) = (8 * k + 5) * s + 4 * k + 2 by ring] at h

/-- Since `M_s(-1) = (-1)^s`, `u + 1` is coprime to `M_s(u)` for ALL `s : ℕ` and ALL `u : ℤ`. -/
theorem isCoprime_add_one_M_eval (s : ℕ) (u : ℤ) :
    IsCoprime (u + 1) ((M ℤ s).eval u) := by
  have hsub : u - (-1) ∣ (M ℤ s).eval u - (M ℤ s).eval (-1) := sub_dvd_eval_sub u (-1) (M ℤ s)
  rw [sub_neg_eq_add, M_eval_neg_one] at hsub
  rcases hsub with ⟨k, hk⟩
  have hsq : ((s : ℤ).negOnePow : ℤ) * ((s : ℤ).negOnePow : ℤ) = 1 := by
    rcases Int.units_eq_one_or ((s : ℤ).negOnePow) with h | h <;> rw [h] <;> push_cast
  refine ⟨-k * (s : ℤ).negOnePow, (s : ℤ).negOnePow, ?_⟩
  linear_combination (s : ℤ).negOnePow * hk + hsq

/-- For ALL `s : ℕ` and ALL `u : ℤ`, `u * (u + 1)` is coprime to `M_s(u)`. -/
theorem isCoprime_mul_add_one_M_eval (s : ℕ) (u : ℤ) :
    IsCoprime (u * (u + 1)) ((M ℤ s).eval u) :=
  (isCoprime_self_M_eval s u).mul_left (isCoprime_add_one_M_eval s u)

/-- If `d ∣ u * (u + 1)` (in particular if `d ∣ u` or `d ∣ u + 1`),
then `M_s(u)` is coprime to `d` for ALL `s : ℕ`. -/
theorem isCoprime_M_eval_of_dvd_mul_add_one (s : ℕ) {u d : ℤ} (hd : d ∣ u * (u + 1)) :
    IsCoprime ((M ℤ s).eval u) d := by
  rcases hd with ⟨m, hm⟩
  rcases isCoprime_mul_add_one_M_eval s u with ⟨a, b, hab⟩
  exact ⟨b, a * m, by linear_combination hab - a * hm⟩

/-- Since `P_s(1) = 1`, `u - 1` is coprime to `P_s(u)` for ALL `s : ℕ` and ALL `u : ℤ`. -/
theorem isCoprime_sub_one_P_eval (s : ℕ) (u : ℤ) :
    IsCoprime (u - 1) ((P ℤ s).eval u) := by
  have hsub : u - 1 ∣ (P ℤ s).eval u - (P ℤ s).eval 1 := sub_dvd_eval_sub u 1 (P ℤ s)
  rw [P_eval_one] at hsub
  rcases hsub with ⟨k, hk⟩
  refine ⟨-k, 1, ?_⟩
  linear_combination hk

/-- For ALL `s : ℕ` and ALL `u : ℤ`, `u * (u - 1)` is coprime to `P_s(u)`. -/
theorem isCoprime_mul_sub_one_P_eval (s : ℕ) (u : ℤ) :
    IsCoprime (u * (u - 1)) ((P ℤ s).eval u) :=
  (isCoprime_self_P_eval s u).mul_left (isCoprime_sub_one_P_eval s u)

/-- If `d ∣ u * (u - 1)` (in particular if `d ∣ u` or `d ∣ u - 1`),
then `P_s(u)` is coprime to `d` for ALL `s : ℕ`. -/
theorem isCoprime_P_eval_of_dvd_mul_sub_one (s : ℕ) {u d : ℤ} (hd : d ∣ u * (u - 1)) :
    IsCoprime ((P ℤ s).eval u) d := by
  rcases hd with ⟨m, hm⟩
  rcases isCoprime_mul_sub_one_P_eval s u with ⟨a, b, hab⟩
  exact ⟨b, a * m, by linear_combination hab - a * hm⟩

/-- For ALL `k, s : ℕ` and ALL `u ≥ 1` with `(8k + 7) ∣ u * (u + 1)`,
`M_{(8k+7)s+4k+3}(u)` is NEVER a square! -/
theorem not_isSquare_M_comp_T_odd_eval_of_eight_mul_add_seven_dvd_mul_add_one (k s : ℕ) {u : ℤ}
    (hu : 1 ≤ u) (hdvd : (8 * (k : ℤ) + 7) ∣ u * (u + 1)) :
    ¬ IsSquare ((M ℤ ((8 * (k : ℤ) + 7) * (s : ℤ) + 4 * (k : ℤ) + 3)).eval u) :=
  not_isSquare_M_comp_T_odd_eval_of_four_mul_add_three k s hu
    (isCoprime_M_eval_of_dvd_mul_add_one s hdvd)

/-- For ALL `s : ℕ` and ALL `u ≥ 1` with `5 ∣ u * (u + 1)` (e.g. `5 ∣ u` or `5 ∣ u + 1`),
`M_{5s+2}(u)` is NEVER a square! -/
theorem not_isSquare_M_five_mul_add_two_eval_of_five_dvd_mul_add_one (s : ℕ) {u : ℤ}
    (hu : 1 ≤ u) (hu5 : (5 : ℤ) ∣ u * (u + 1)) :
    ¬ IsSquare ((M ℤ (5 * (s : ℤ) + 2)).eval u) := by
  refine not_isSquare_M_five_mul_add_two_eval_of_not_five_dvd_M s hu ?_
  intro hdvdM
  have hcop := isCoprime_M_eval_of_dvd_mul_add_one s hu5
  have h5_dvd : (5 : ℤ) ∣ 1 := hcop.isUnit_of_dvd' hdvdM dvd_rfl |>.dvd
  omega

/-- For ALL `s : ℕ` and ALL `u ≥ 2` with `5 ∣ u * (u - 1)` (e.g. `5 ∣ u` or `5 ∣ u - 1`),
`P_{5s+2}(u)` is NEVER a square! -/
theorem not_isSquare_P_five_mul_add_two_eval_of_five_dvd_mul_sub_one (s : ℕ) {u : ℤ}
    (hu : 2 ≤ u) (hu5 : (5 : ℤ) ∣ u * (u - 1)) :
    ¬ IsSquare ((P ℤ (5 * (s : ℤ) + 2)).eval u) := by
  refine not_isSquare_P_five_mul_add_two_eval_of_not_five_dvd_P s hu ?_
  intro hdvdP
  have hcop := isCoprime_P_eval_of_dvd_mul_sub_one s hu5
  have h5_dvd : (5 : ℤ) ∣ 1 := hcop.isUnit_of_dvd' hdvdP dvd_rfl |>.dvd
  omega

/-- For ALL `k, s : ℕ` (prime or composite `8k + 3`!) and ALL even `u ≥ 1` (`2 ∣ u`)
with `(8k + 3) ∣ u * (u - 1)`, `P_{(8k+3)s+4k+1}(u)` is NEVER a square! -/
theorem not_isSquare_P_comp_T_odd_eval_of_eight_mul_add_three_dvd_mul_sub_one (k s : ℕ) {u : ℤ}
    (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u) (hdvd : (8 * (k : ℤ) + 3) ∣ u * (u - 1)) :
    ¬ IsSquare ((P ℤ ((8 * (k : ℤ) + 3) * (s : ℤ) + 4 * (k : ℤ) + 1)).eval u) := by
  have hcop : IsCoprime ((P ℤ s).eval u) (2 * ((4 * k + 1 : ℕ) : ℤ) + 1) := by
    have h := isCoprime_P_eval_of_dvd_mul_sub_one s hdvd
    rwa [show 2 * ((4 * k + 1 : ℕ) : ℤ) + 1 = 8 * (k : ℤ) + 3 by push_cast; ring]
  have hv_even : (2 : ℤ) ∣ (T ℤ (2 * (s : ℤ) + 1)).eval u := by
    rw [T_odd_eval_eq_mul_Phi_eval]
    exact dvd_mul_of_dvd_left heven _
  have hnot : ¬ IsSquare ((P ℤ (4 * k + 1 : ℕ)).eval ((T ℤ (2 * (s : ℤ) + 1)).eval u)) := by
    have h := not_isSquare_P_four_mul_add_one_eval_of_two_dvd k hv_even
    rwa [show 4 * (k : ℤ) + 1 = ((4 * k + 1 : ℕ) : ℤ) by push_cast; ring] at h
  have h := not_isSquare_P_comp_T_odd_eval_right (s := s) (r := 4 * k + 1) hu hcop hnot
  rwa [show 2 * (s : ℤ) * ((4 * k + 1 : ℕ) : ℤ) + (s : ℤ) + ((4 * k + 1 : ℕ) : ℤ) =
    (8 * (k : ℤ) + 3) * (s : ℤ) + 4 * (k : ℤ) + 1 by push_cast; ring] at h

/-- For ALL `k, s : ℕ` and ALL `u ≥ 1` with `(8k + 7) ∣ u * (u + 1)`,
`U_{2((8k+7)s+4k+3)}(u)` is NEVER a square! -/
theorem not_isSquare_U_two_mul_comp_T_odd_eval_of_eight_mul_add_seven_dvd_mul_add_one
    (k s : ℕ) {u : ℤ} (hu : 1 ≤ u) (hdvd : (8 * (k : ℤ) + 7) ∣ u * (u + 1)) :
    ¬ IsSquare ((U ℤ (2 * ((8 * (k : ℤ) + 7) * (s : ℤ) + 4 * (k : ℤ) + 3))).eval u) :=
  not_isSquare_U_two_mul_comp_T_odd_eval_of_four_mul_add_three k s hu
    (isCoprime_M_eval_of_dvd_mul_add_one s hdvd)

/-- For ALL `k, s : ℕ` (prime or composite `8k + 3`!) and ALL even `u ≥ 1` (`2 ∣ u`)
with `(8k + 3) ∣ u * (u - 1)`, `U_{2((8k+3)s+4k+1)}(u)` is NEVER a square! -/
theorem not_isSquare_U_two_mul_comp_T_odd_eval_of_eight_mul_add_three_dvd_mul_sub_one
    (k s : ℕ) {u : ℤ} (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u)
    (hdvd : (8 * (k : ℤ) + 3) ∣ u * (u - 1)) :
    ¬ IsSquare ((U ℤ (2 * ((8 * (k : ℤ) + 3) * (s : ℤ) + 4 * (k : ℤ) + 1))).eval u) := by
  have hnotP : ¬ IsSquare ((P ℤ ((8 * k + 3) * s + 4 * k + 1 : ℕ)).eval u) := by
    have h := not_isSquare_P_comp_T_odd_eval_of_eight_mul_add_three_dvd_mul_sub_one
      k s hu heven hdvd
    rwa [show (8 * (k : ℤ) + 3) * (s : ℤ) + 4 * (k : ℤ) + 1 =
      (((8 * k + 3) * s + 4 * k + 1 : ℕ) : ℤ) by push_cast; ring] at h
  have h := not_isSquare_U_two_mul_eval_of_not_isSquare_P_eval
    ((8 * k + 3) * s + 4 * k + 1) hu hnotP
  rwa [show (((8 * k + 3) * s + 4 * k + 1 : ℕ) : ℤ) =
    (8 * (k : ℤ) + 3) * (s : ℤ) + 4 * (k : ℤ) + 1 by push_cast; ring] at h

/-- For ALL `k, s : ℕ` (prime or composite `8k + 5`!) and ALL even `u ≥ 1` (`2 ∣ u`)
with `(8k + 5) ∣ u * (u + 1)`, `M_{(8k+5)s+4k+2}(u)` is NEVER a square! -/
theorem not_isSquare_M_comp_T_odd_eval_of_eight_mul_add_five_dvd_mul_add_one (k s : ℕ) {u : ℤ}
    (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u) (hdvd : (8 * (k : ℤ) + 5) ∣ u * (u + 1)) :
    ¬ IsSquare ((M ℤ ((8 * (k : ℤ) + 5) * (s : ℤ) + 4 * (k : ℤ) + 2)).eval u) := by
  have hcop : IsCoprime ((M ℤ s).eval u) (2 * ((4 * k + 2 : ℕ) : ℤ) + 1) := by
    have h := isCoprime_M_eval_of_dvd_mul_add_one s hdvd
    rwa [show 2 * ((4 * k + 2 : ℕ) : ℤ) + 1 = 8 * (k : ℤ) + 5 by push_cast; ring]
  have hv_even : (2 : ℤ) ∣ (T ℤ (2 * (s : ℤ) + 1)).eval u := by
    rw [T_odd_eval_eq_mul_Phi_eval]
    exact dvd_mul_of_dvd_left heven _
  have hnot : ¬ IsSquare ((M ℤ (4 * k + 2 : ℕ)).eval ((T ℤ (2 * (s : ℤ) + 1)).eval u)) := by
    have h := not_isSquare_M_four_mul_add_two_eval_of_two_dvd k hv_even
    rwa [show 4 * (k : ℤ) + 2 = ((4 * k + 2 : ℕ) : ℤ) by push_cast; ring] at h
  have h := not_isSquare_M_comp_T_odd_eval_right (s := s) (r := 4 * k + 2) hu hcop hnot
  rwa [show 2 * (s : ℤ) * ((4 * k + 2 : ℕ) : ℤ) + (s : ℤ) + ((4 * k + 2 : ℕ) : ℤ) =
    (8 * (k : ℤ) + 5) * (s : ℤ) + 4 * (k : ℤ) + 2 by push_cast; ring] at h

/-- For ALL `k, s : ℕ` (prime or composite `8k + 5`!) and ALL even `u ≥ 1` (`2 ∣ u`)
with `(8k + 5) ∣ u * (u - 1)`, `P_{(8k+5)s+4k+2}(u)` is NEVER a square! -/
theorem not_isSquare_P_comp_T_odd_eval_of_eight_mul_add_five_dvd_mul_sub_one (k s : ℕ) {u : ℤ}
    (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u) (hdvd : (8 * (k : ℤ) + 5) ∣ u * (u - 1)) :
    ¬ IsSquare ((P ℤ ((8 * (k : ℤ) + 5) * (s : ℤ) + 4 * (k : ℤ) + 2)).eval u) := by
  have hcop : IsCoprime ((P ℤ s).eval u) (2 * ((4 * k + 2 : ℕ) : ℤ) + 1) := by
    have h := isCoprime_P_eval_of_dvd_mul_sub_one s hdvd
    rwa [show 2 * ((4 * k + 2 : ℕ) : ℤ) + 1 = 8 * (k : ℤ) + 5 by push_cast; ring]
  have hv_even : (2 : ℤ) ∣ (T ℤ (2 * (s : ℤ) + 1)).eval u := by
    rw [T_odd_eval_eq_mul_Phi_eval]
    exact dvd_mul_of_dvd_left heven _
  have hnot : ¬ IsSquare ((P ℤ (4 * k + 2 : ℕ)).eval ((T ℤ (2 * (s : ℤ) + 1)).eval u)) := by
    have h := not_isSquare_P_four_mul_add_two_eval_of_two_dvd k hv_even
    rwa [show 4 * (k : ℤ) + 2 = ((4 * k + 2 : ℕ) : ℤ) by push_cast; ring] at h
  have h := not_isSquare_P_comp_T_odd_eval_right (s := s) (r := 4 * k + 2) hu hcop hnot
  rwa [show 2 * (s : ℤ) * ((4 * k + 2 : ℕ) : ℤ) + (s : ℤ) + ((4 * k + 2 : ℕ) : ℤ) =
    (8 * (k : ℤ) + 5) * (s : ℤ) + 4 * (k : ℤ) + 2 by push_cast; ring] at h

/-- For ALL `k, s : ℕ` (prime or composite `8k + 5`!) and ALL even `u ≥ 1` (`2 ∣ u`)
with `(8k + 5) ∣ u * (u + 1)`, `U_{2((8k+5)s+4k+2)}(u)` is NEVER a square! -/
theorem not_isSquare_U_two_mul_comp_T_odd_eval_of_eight_mul_add_five_dvd_mul_add_one
    (k s : ℕ) {u : ℤ} (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u)
    (hdvd : (8 * (k : ℤ) + 5) ∣ u * (u + 1)) :
    ¬ IsSquare ((U ℤ (2 * ((8 * (k : ℤ) + 5) * (s : ℤ) + 4 * (k : ℤ) + 2))).eval u) := by
  have hnotM : ¬ IsSquare ((M ℤ ((8 * k + 5) * s + 4 * k + 2 : ℕ)).eval u) := by
    have h := not_isSquare_M_comp_T_odd_eval_of_eight_mul_add_five_dvd_mul_add_one
      k s hu heven hdvd
    rwa [show (8 * (k : ℤ) + 5) * (s : ℤ) + 4 * (k : ℤ) + 2 =
      (((8 * k + 5) * s + 4 * k + 2 : ℕ) : ℤ) by push_cast; ring] at h
  have h := not_isSquare_U_two_mul_eval_of_not_isSquare_M_eval
    ((8 * k + 5) * s + 4 * k + 2) hu hnotM
  rwa [show (((8 * k + 5) * s + 4 * k + 2 : ℕ) : ℤ) =
    (8 * (k : ℤ) + 5) * (s : ℤ) + 4 * (k : ℤ) + 2 by push_cast; ring] at h

/-- For ALL `k, s : ℕ` (prime or composite `8k + 5`!) and ALL even `u ≥ 1` (`2 ∣ u`)
with `(8k + 5) ∣ u * (u - 1)`, `U_{2((8k+5)s+4k+2)}(u)` is NEVER a square! -/
theorem not_isSquare_U_two_mul_comp_T_odd_eval_of_eight_mul_add_five_dvd_mul_sub_one
    (k s : ℕ) {u : ℤ} (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u)
    (hdvd : (8 * (k : ℤ) + 5) ∣ u * (u - 1)) :
    ¬ IsSquare ((U ℤ (2 * ((8 * (k : ℤ) + 5) * (s : ℤ) + 4 * (k : ℤ) + 2))).eval u) := by
  have hnotP : ¬ IsSquare ((P ℤ ((8 * k + 5) * s + 4 * k + 2 : ℕ)).eval u) := by
    have h := not_isSquare_P_comp_T_odd_eval_of_eight_mul_add_five_dvd_mul_sub_one
      k s hu heven hdvd
    rwa [show (8 * (k : ℤ) + 5) * (s : ℤ) + 4 * (k : ℤ) + 2 =
      (((8 * k + 5) * s + 4 * k + 2 : ℕ) : ℤ) by push_cast; ring] at h
  have h := not_isSquare_U_two_mul_eval_of_not_isSquare_P_eval
    ((8 * k + 5) * s + 4 * k + 2) hu hnotP
  rwa [show (((8 * k + 5) * s + 4 * k + 2 : ℕ) : ℤ) =
    (8 * (k : ℤ) + 5) * (s : ℤ) + 4 * (k : ℤ) + 2 by push_cast; ring] at h

/-- For ANY prime `p = 8k + 5 ≡ 5 (mod 8)` (`r = 4k + 2`), ALL `s : ℕ`, and ALL even `u ≥ 1`
(`2 ∣ u`), `U_{2((8k+5)s+4k+2)}(u)` is NEVER a square! -/
theorem not_isSquare_U_two_mul_comp_T_odd_eval_of_prime_eight_mul_add_five {k s : ℕ}
    (hp : Nat.Prime (2 * (4 * k + 2) + 1)) {u : ℤ} (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u) :
    ¬ IsSquare ((U ℤ (2 * ((8 * (k : ℤ) + 5) * (s : ℤ) + 4 * (k : ℤ) + 2))).eval u) := by
  have hnotM : ¬ IsSquare ((M ℤ (2 * s * (4 * k + 2) + s + (4 * k + 2) : ℕ)).eval u) := by
    have h := not_isSquare_M_comp_T_odd_eval_of_prime_eight_mul_add_five (s := s) hp hu heven
    rwa [show 2 * (s : ℤ) * (4 * (k : ℤ) + 2) + (s : ℤ) + (4 * (k : ℤ) + 2) =
      ((2 * s * (4 * k + 2) + s + (4 * k + 2) : ℕ) : ℤ) by push_cast; ring] at h
  have h := not_isSquare_U_two_mul_eval_of_not_isSquare_M_eval
    (2 * s * (4 * k + 2) + s + (4 * k + 2)) hu hnotM
  rwa [show ((2 * s * (4 * k + 2) + s + (4 * k + 2) : ℕ) : ℤ) =
    (8 * (k : ℤ) + 5) * (s : ℤ) + 4 * (k : ℤ) + 2 by push_cast; ring] at h

/-- For ANY prime `p = 8k + 5 ≡ 5 (mod 8)` (`r = 4k + 2`), ALL `s : ℕ`, ALL even `u ≥ 1`
(`2 ∣ u`), and `c ≠ 0` with `2 * c * u` a square, `c * U_{4((8k+5)s+4k+2)+1}(u)` is NEVER a square! -/
theorem not_isSquare_mul_U_four_mul_add_one_comp_T_odd_eval_of_prime_eight_mul_add_five
    {k s : ℕ} (hp : Nat.Prime (2 * (4 * k + 2) + 1)) {u c : ℤ}
    (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u) (hc : c ≠ 0) (hcu : IsSquare (2 * c * u)) :
    ¬ IsSquare (c * (U ℤ (4 * ((8 * (k : ℤ) + 5) * (s : ℤ) + 4 * (k : ℤ) + 2) + 1)).eval u) := by
  have hnotU : ¬ IsSquare ((U ℤ (2 * (((8 * k + 5) * s + 4 * k + 2 : ℕ) : ℤ))).eval u) := by
    have h := not_isSquare_U_two_mul_comp_T_odd_eval_of_prime_eight_mul_add_five
      (s := s) hp hu heven
    rwa [show (8 * (k : ℤ) + 5) * (s : ℤ) + 4 * (k : ℤ) + 2 =
      (((8 * k + 5) * s + 4 * k + 2 : ℕ) : ℤ) by push_cast; ring] at h
  have h := not_isSquare_mul_U_four_mul_add_one_eval_of_not_isSquare_U_two_mul_eval
    ((8 * k + 5) * s + 4 * k + 2) hu hc hcu hnotU
  rwa [show (((8 * k + 5) * s + 4 * k + 2 : ℕ) : ℤ) =
    (8 * (k : ℤ) + 5) * (s : ℤ) + 4 * (k : ℤ) + 2 by push_cast; ring] at h

/-- For ANY prime `p = 8k + 3 ≡ 3 (mod 8)` (`r = 4k + 1`), ALL `s : ℕ`, ALL even `u ≥ 1`
(`2 ∣ u`), and `c ≠ 0` with `2 * c * u` a square, `c * U_{4((8k+3)s+4k+1)+1}(u)` is NEVER a square! -/
theorem not_isSquare_mul_U_four_mul_add_one_comp_T_odd_eval_of_prime_eight_mul_add_three
    {k s : ℕ} (hp : Nat.Prime (2 * (4 * k + 1) + 1)) {u c : ℤ}
    (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u) (hc : c ≠ 0) (hcu : IsSquare (2 * c * u)) :
    ¬ IsSquare (c * (U ℤ (4 * ((8 * (k : ℤ) + 3) * (s : ℤ) + 4 * (k : ℤ) + 1) + 1)).eval u) := by
  have hnotPhi : ¬ IsSquare ((Phi ℤ ((8 * k + 3) * s + 4 * k + 1)).eval u) := by
    have h := not_isSquare_Phi_comp_T_odd_eval_of_prime_eight_mul_add_three (s := s) hp hu heven
    rwa [show 2 * s * (4 * k + 1) + s + (4 * k + 1) = (8 * k + 3) * s + 4 * k + 1 by ring] at h
  have h := not_isSquare_mul_U_four_mul_add_one_eval_of_not_isSquare_Phi_eval
    ((8 * k + 3) * s + 4 * k + 1) hu hc hcu hnotPhi
  rwa [show (((8 * k + 3) * s + 4 * k + 1 : ℕ) : ℤ) =
    (8 * (k : ℤ) + 3) * (s : ℤ) + 4 * (k : ℤ) + 1 by push_cast; ring] at h

/-- Master Odd-Index Non-Squareness Lift to `c * T_{2(2sr+s+r)+1}(u)` for odd `r` with `2r + 1` prime:
If `(r : ℤ).negOnePow = -1`, `2r + 1` is prime, and `Phi_r(v)` is never a square for `v ≥ 2`,
then for ALL `s : ℕ`, `u ≥ 2`, and `c ≠ 0` with `c * u` a square,
`c * T_{2(2sr+s+r)+1}(u)` is NEVER a square! -/
theorem not_isSquare_mul_T_odd_comp_T_odd_eval_of_odd_prime {r s : ℕ}
    (hr : (r : ℤ).negOnePow = -1) (hp : Nat.Prime (2 * r + 1))
    (hnot_v : ∀ {v : ℤ}, 2 ≤ v → ¬ IsSquare ((Phi ℤ r).eval v))
    {u c : ℤ} (hu : 2 ≤ u) (hc : c ≠ 0) (hcu : IsSquare (c * u)) :
    ¬ IsSquare (c * (T ℤ (2 * (2 * (s : ℤ) * (r : ℤ) + (s : ℤ) + (r : ℤ)) + 1)).eval u) := by
  have hnotPhi := not_isSquare_Phi_comp_T_odd_eval_of_odd_prime (s := s) hr hp @hnot_v hu
  have h := not_isSquare_mul_T_odd_eval_of_not_isSquare_Phi_eval
    (2 * s * r + s + r) (by linarith) hc hcu hnotPhi
  rwa [show ((2 * s * r + s + r : ℕ) : ℤ) =
    2 * (s : ℤ) * (r : ℤ) + (s : ℤ) + (r : ℤ) by push_cast; ring] at h

/-- Master Odd-Index Non-Squareness Lift to `c * U_{4(2sr+s+r)+1}(u)` for odd `r` with `2r + 1` prime:
If `(r : ℤ).negOnePow = -1`, `2r + 1` is prime, and `Phi_r(v)` is never a square for `v ≥ 2`,
then for ALL `s : ℕ`, `u ≥ 2`, and `c ≠ 0` with `2 * c * u` a square,
`c * U_{4(2sr+s+r)+1}(u)` is NEVER a square! -/
theorem not_isSquare_mul_U_four_mul_add_one_comp_T_odd_eval_of_odd_prime {r s : ℕ}
    (hr : (r : ℤ).negOnePow = -1) (hp : Nat.Prime (2 * r + 1))
    (hnot_v : ∀ {v : ℤ}, 2 ≤ v → ¬ IsSquare ((Phi ℤ r).eval v))
    {u c : ℤ} (hu : 2 ≤ u) (hc : c ≠ 0) (hcu : IsSquare (2 * c * u)) :
    ¬ IsSquare (c * (U ℤ (4 * (2 * (s : ℤ) * (r : ℤ) + (s : ℤ) + (r : ℤ)) + 1)).eval u) := by
  have hnotPhi := not_isSquare_Phi_comp_T_odd_eval_of_odd_prime (s := s) hr hp @hnot_v hu
  have h := not_isSquare_mul_U_four_mul_add_one_eval_of_not_isSquare_Phi_eval
    (2 * s * r + s + r) (by linarith) hc hcu hnotPhi
  rwa [show ((2 * s * r + s + r : ℕ) : ℤ) =
    2 * (s : ℤ) * (r : ℤ) + (s : ℤ) + (r : ℤ) by push_cast; ring] at h

/-- For ALL `k, s : ℕ` (prime or composite `8k + 3`!), ALL even `u ≥ 1` (`2 ∣ u`)
with `(8k + 3) ∣ u^2 - 1`, and `c ≠ 0` with `c * u` a square,
`c * T_{2((8k+3)s+4k+1)+1}(u)` is NEVER a square! -/
theorem not_isSquare_mul_T_odd_comp_T_odd_eval_of_eight_mul_add_three_dvd_sq_sub_one
    (k s : ℕ) {u c : ℤ} (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u)
    (hdvd : (8 * (k : ℤ) + 3) ∣ u ^ 2 - 1) (hc : c ≠ 0) (hcu : IsSquare (c * u)) :
    ¬ IsSquare (c * (T ℤ (2 * ((8 * (k : ℤ) + 3) * (s : ℤ) + 4 * (k : ℤ) + 1) + 1)).eval u) := by
  have hnotPhi := not_isSquare_Phi_comp_T_odd_eval_of_eight_mul_add_three_dvd_sq_sub_one
    k s hu heven hdvd
  have h := not_isSquare_mul_T_odd_eval_of_not_isSquare_Phi_eval
    ((8 * k + 3) * s + 4 * k + 1) hu hc hcu hnotPhi
  rwa [show (((8 * k + 3) * s + 4 * k + 1 : ℕ) : ℤ) =
    (8 * (k : ℤ) + 3) * (s : ℤ) + 4 * (k : ℤ) + 1 by push_cast; ring] at h

/-- For ALL `k, s : ℕ` (prime or composite `8k + 5`!), ALL even `u ≥ 1` (`2 ∣ u`)
with `(8k + 5) ∣ u^2 - 1`, and `c ≠ 0` with `c * u` a square,
`c * T_{2((8k+5)s+4k+2)+1}(u)` is NEVER a square! -/
theorem not_isSquare_mul_T_odd_comp_T_odd_eval_of_eight_mul_add_five_dvd_sq_sub_one
    (k s : ℕ) {u c : ℤ} (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u)
    (hdvd : (8 * (k : ℤ) + 5) ∣ u ^ 2 - 1) (hc : c ≠ 0) (hcu : IsSquare (c * u)) :
    ¬ IsSquare (c * (T ℤ (2 * ((8 * (k : ℤ) + 5) * (s : ℤ) + 4 * (k : ℤ) + 2) + 1)).eval u) := by
  have hnotPhi := not_isSquare_Phi_comp_T_odd_eval_of_eight_mul_add_five_dvd_sq_sub_one
    k s hu heven hdvd
  have h := not_isSquare_mul_T_odd_eval_of_not_isSquare_Phi_eval
    ((8 * k + 5) * s + 4 * k + 2) hu hc hcu hnotPhi
  rwa [show (((8 * k + 5) * s + 4 * k + 2 : ℕ) : ℤ) =
    (8 * (k : ℤ) + 5) * (s : ℤ) + 4 * (k : ℤ) + 2 by push_cast; ring] at h

/-- For ALL `k, s : ℕ` (prime or composite `8k + 3`!), ALL even `u ≥ 1` (`2 ∣ u`)
with `(8k + 3) ∣ u^2 - 1`, and `c ≠ 0` with `2 * c * u` a square,
`c * U_{4((8k+3)s+4k+1)+1}(u)` is NEVER a square! -/
theorem not_isSquare_mul_U_four_mul_add_one_comp_T_odd_eval_of_eight_mul_add_three_dvd_sq_sub_one
    (k s : ℕ) {u c : ℤ} (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u)
    (hdvd : (8 * (k : ℤ) + 3) ∣ u ^ 2 - 1) (hc : c ≠ 0) (hcu : IsSquare (2 * c * u)) :
    ¬ IsSquare (c * (U ℤ (4 * ((8 * (k : ℤ) + 3) * (s : ℤ) + 4 * (k : ℤ) + 1) + 1)).eval u) := by
  have hnotPhi := not_isSquare_Phi_comp_T_odd_eval_of_eight_mul_add_three_dvd_sq_sub_one
    k s hu heven hdvd
  have h := not_isSquare_mul_U_four_mul_add_one_eval_of_not_isSquare_Phi_eval
    ((8 * k + 3) * s + 4 * k + 1) hu hc hcu hnotPhi
  rwa [show (((8 * k + 3) * s + 4 * k + 1 : ℕ) : ℤ) =
    (8 * (k : ℤ) + 3) * (s : ℤ) + 4 * (k : ℤ) + 1 by push_cast; ring] at h

/-- For ALL `k, s : ℕ` (prime or composite `8k + 5`!), ALL even `u ≥ 1` (`2 ∣ u`)
with `(8k + 5) ∣ u^2 - 1`, and `c ≠ 0` with `2 * c * u` a square,
`c * U_{4((8k+5)s+4k+2)+1}(u)` is NEVER a square! -/
theorem not_isSquare_mul_U_four_mul_add_one_comp_T_odd_eval_of_eight_mul_add_five_dvd_sq_sub_one
    (k s : ℕ) {u c : ℤ} (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u)
    (hdvd : (8 * (k : ℤ) + 5) ∣ u ^ 2 - 1) (hc : c ≠ 0) (hcu : IsSquare (2 * c * u)) :
    ¬ IsSquare (c * (U ℤ (4 * ((8 * (k : ℤ) + 5) * (s : ℤ) + 4 * (k : ℤ) + 2) + 1)).eval u) := by
  have hnotPhi := not_isSquare_Phi_comp_T_odd_eval_of_eight_mul_add_five_dvd_sq_sub_one
    k s hu heven hdvd
  have h := not_isSquare_mul_U_four_mul_add_one_eval_of_not_isSquare_Phi_eval
    ((8 * k + 5) * s + 4 * k + 2) hu hc hcu hnotPhi
  rwa [show (((8 * k + 5) * s + 4 * k + 2 : ℕ) : ℤ) =
    (8 * (k : ℤ) + 5) * (s : ℤ) + 4 * (k : ℤ) + 2 by push_cast; ring] at h

/-- For ALL `k, s : ℕ`, `u ≥ 1` with `IsCoprime (M_s(u)) (8k + 7)`
(in particular whenever `(8k + 7) ∣ u * (u + 1)`), and `c ≠ 0` with `2 * c * u` a square,
`c * U_{4((8k+7)s+4k+3)+1}(u)` is NEVER a square! -/
theorem not_isSquare_mul_U_four_mul_add_one_comp_T_odd_eval_of_four_mul_add_three
    (k s : ℕ) {u c : ℤ} (hu : 1 ≤ u) (hcop : IsCoprime ((M ℤ s).eval u) (8 * (k : ℤ) + 7))
    (hc : c ≠ 0) (hcu : IsSquare (2 * c * u)) :
    ¬ IsSquare (c * (U ℤ (4 * ((8 * (k : ℤ) + 7) * (s : ℤ) + 4 * (k : ℤ) + 3) + 1)).eval u) := by
  have hnotU : ¬ IsSquare ((U ℤ (2 * (((8 * k + 7) * s + 4 * k + 3 : ℕ) : ℤ))).eval u) := by
    have h := not_isSquare_U_two_mul_comp_T_odd_eval_of_four_mul_add_three k s hu hcop
    rwa [show (8 * (k : ℤ) + 7) * (s : ℤ) + 4 * (k : ℤ) + 3 =
      (((8 * k + 7) * s + 4 * k + 3 : ℕ) : ℤ) by push_cast; ring] at h
  have h := not_isSquare_mul_U_four_mul_add_one_eval_of_not_isSquare_U_two_mul_eval
    ((8 * k + 7) * s + 4 * k + 3) hu hc hcu hnotU
  rwa [show (((8 * k + 7) * s + 4 * k + 3 : ℕ) : ℤ) =
    (8 * (k : ℤ) + 7) * (s : ℤ) + 4 * (k : ℤ) + 3 by push_cast; ring] at h

/-- For ALL `k, s : ℕ`, `u ≥ 1` with `(8k + 7) ∣ u * (u + 1)`, and `c ≠ 0` with `2 * c * u` a square,
`c * U_{4((8k+7)s+4k+3)+1}(u)` is NEVER a square! -/
theorem not_isSquare_mul_U_four_mul_add_one_comp_T_odd_eval_of_eight_mul_add_seven_dvd_mul_add_one
    (k s : ℕ) {u c : ℤ} (hu : 1 ≤ u) (hdvd : (8 * (k : ℤ) + 7) ∣ u * (u + 1))
    (hc : c ≠ 0) (hcu : IsSquare (2 * c * u)) :
    ¬ IsSquare (c * (U ℤ (4 * ((8 * (k : ℤ) + 7) * (s : ℤ) + 4 * (k : ℤ) + 3) + 1)).eval u) :=
  not_isSquare_mul_U_four_mul_add_one_comp_T_odd_eval_of_four_mul_add_three k s hu
    (isCoprime_M_eval_of_dvd_mul_add_one s hdvd) hc hcu

/-- For ALL `k, s : ℕ` (prime or composite `8k + 3`!), ALL even `u ≥ 1` (`2 ∣ u`)
with `(8k + 3) ∣ u * (u - 1)`, and `c ≠ 0` with `2 * c * u` a square,
`c * U_{4((8k+3)s+4k+1)+1}(u)` is NEVER a square! -/
theorem not_isSquare_mul_U_four_mul_add_one_comp_T_odd_eval_of_eight_mul_add_three_dvd_mul_sub_one
    (k s : ℕ) {u c : ℤ} (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u)
    (hdvd : (8 * (k : ℤ) + 3) ∣ u * (u - 1)) (hc : c ≠ 0) (hcu : IsSquare (2 * c * u)) :
    ¬ IsSquare (c * (U ℤ (4 * ((8 * (k : ℤ) + 3) * (s : ℤ) + 4 * (k : ℤ) + 1) + 1)).eval u) := by
  have hnotU : ¬ IsSquare ((U ℤ (2 * (((8 * k + 3) * s + 4 * k + 1 : ℕ) : ℤ))).eval u) := by
    have h := not_isSquare_U_two_mul_comp_T_odd_eval_of_eight_mul_add_three_dvd_mul_sub_one
      k s hu heven hdvd
    rwa [show (8 * (k : ℤ) + 3) * (s : ℤ) + 4 * (k : ℤ) + 1 =
      (((8 * k + 3) * s + 4 * k + 1 : ℕ) : ℤ) by push_cast; ring] at h
  have h := not_isSquare_mul_U_four_mul_add_one_eval_of_not_isSquare_U_two_mul_eval
    ((8 * k + 3) * s + 4 * k + 1) hu hc hcu hnotU
  rwa [show (((8 * k + 3) * s + 4 * k + 1 : ℕ) : ℤ) =
    (8 * (k : ℤ) + 3) * (s : ℤ) + 4 * (k : ℤ) + 1 by push_cast; ring] at h

/-- For ALL `k, s : ℕ` (prime or composite `8k + 5`!), ALL even `u ≥ 1` (`2 ∣ u`)
with `(8k + 5) ∣ u * (u + 1)`, and `c ≠ 0` with `2 * c * u` a square,
`c * U_{4((8k+5)s+4k+2)+1}(u)` is NEVER a square! -/
theorem not_isSquare_mul_U_four_mul_add_one_comp_T_odd_eval_of_eight_mul_add_five_dvd_mul_add_one
    (k s : ℕ) {u c : ℤ} (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u)
    (hdvd : (8 * (k : ℤ) + 5) ∣ u * (u + 1)) (hc : c ≠ 0) (hcu : IsSquare (2 * c * u)) :
    ¬ IsSquare (c * (U ℤ (4 * ((8 * (k : ℤ) + 5) * (s : ℤ) + 4 * (k : ℤ) + 2) + 1)).eval u) := by
  have hnotU : ¬ IsSquare ((U ℤ (2 * (((8 * k + 5) * s + 4 * k + 2 : ℕ) : ℤ))).eval u) := by
    have h := not_isSquare_U_two_mul_comp_T_odd_eval_of_eight_mul_add_five_dvd_mul_add_one
      k s hu heven hdvd
    rwa [show (8 * (k : ℤ) + 5) * (s : ℤ) + 4 * (k : ℤ) + 2 =
      (((8 * k + 5) * s + 4 * k + 2 : ℕ) : ℤ) by push_cast; ring] at h
  have h := not_isSquare_mul_U_four_mul_add_one_eval_of_not_isSquare_U_two_mul_eval
    ((8 * k + 5) * s + 4 * k + 2) hu hc hcu hnotU
  rwa [show (((8 * k + 5) * s + 4 * k + 2 : ℕ) : ℤ) =
    (8 * (k : ℤ) + 5) * (s : ℤ) + 4 * (k : ℤ) + 2 by push_cast; ring] at h

/-- For ALL `k, s : ℕ` (prime or composite `8k + 5`!), ALL even `u ≥ 1` (`2 ∣ u`)
with `(8k + 5) ∣ u * (u - 1)`, and `c ≠ 0` with `2 * c * u` a square,
`c * U_{4((8k+5)s+4k+2)+1}(u)` is NEVER a square! -/
theorem not_isSquare_mul_U_four_mul_add_one_comp_T_odd_eval_of_eight_mul_add_five_dvd_mul_sub_one
    (k s : ℕ) {u c : ℤ} (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u)
    (hdvd : (8 * (k : ℤ) + 5) ∣ u * (u - 1)) (hc : c ≠ 0) (hcu : IsSquare (2 * c * u)) :
    ¬ IsSquare (c * (U ℤ (4 * ((8 * (k : ℤ) + 5) * (s : ℤ) + 4 * (k : ℤ) + 2) + 1)).eval u) := by
  have hnotU : ¬ IsSquare ((U ℤ (2 * (((8 * k + 5) * s + 4 * k + 2 : ℕ) : ℤ))).eval u) := by
    have h := not_isSquare_U_two_mul_comp_T_odd_eval_of_eight_mul_add_five_dvd_mul_sub_one
      k s hu heven hdvd
    rwa [show (8 * (k : ℤ) + 5) * (s : ℤ) + 4 * (k : ℤ) + 2 =
      (((8 * k + 5) * s + 4 * k + 2 : ℕ) : ℤ) by push_cast; ring] at h
  have h := not_isSquare_mul_U_four_mul_add_one_eval_of_not_isSquare_U_two_mul_eval
    ((8 * k + 5) * s + 4 * k + 2) hu hc hcu hnotU
  rwa [show (((8 * k + 5) * s + 4 * k + 2 : ℕ) : ℤ) =
    (8 * (k : ℤ) + 5) * (s : ℤ) + 4 * (k : ℤ) + 2 by push_cast; ring] at h

/-- For ALL `n : ℕ` with `3 ∣ 2n + 1`, `u ≥ 2`, and `c ≠ 0` with `2 * c * u` a square,
`c * U_{4n+1}(u)` is NEVER a square! -/
theorem not_isSquare_mul_U_four_mul_add_one_eval_of_three_dvd_two_mul_add_one {n : ℕ} {u c : ℤ}
    (hdvd : (3 : ℤ) ∣ 2 * (n : ℤ) + 1) (hu : 2 ≤ u) (hc : c ≠ 0) (hcu : IsSquare (2 * c * u)) :
    ¬ IsSquare (c * (U ℤ (4 * (n : ℤ) + 1)).eval u) :=
  not_isSquare_mul_U_four_mul_add_one_eval_of_not_isSquare_Phi_eval n (by linarith) hc hcu
    (not_isSquare_Phi_eval_of_three_dvd_two_mul_add_one hdvd hu)

/-- For ALL `n : ℕ` with `5 ∣ 2n + 1`, `u ≥ 2`, and `c ≠ 0` with `2 * c * u` a square,
`c * U_{4n+1}(u)` is NEVER a square! -/
theorem not_isSquare_mul_U_four_mul_add_one_eval_of_five_dvd_two_mul_add_one {n : ℕ} {u c : ℤ}
    (hdvd : 5 ∣ 2 * n + 1) (hu : 2 ≤ u) (hc : c ≠ 0) (hcu : IsSquare (2 * c * u)) :
    ¬ IsSquare (c * (U ℤ (4 * (n : ℤ) + 1)).eval u) :=
  not_isSquare_mul_U_four_mul_add_one_eval_of_not_isSquare_U_two_mul_eval n (by linarith) hc hcu
    (not_isSquare_U_two_mul_eval_of_five_dvd_two_mul_add_one hdvd hu)

/-- For ALL `n : ℕ` with `7 ∣ 2n + 1`, `u ≥ 2`, and `c ≠ 0` with `2 * c * u` a square,
`c * U_{4n+1}(u)` is NEVER a square! -/
theorem not_isSquare_mul_U_four_mul_add_one_eval_of_seven_dvd_two_mul_add_one {n : ℕ} {u c : ℤ}
    (hdvd : (7 : ℤ) ∣ 2 * (n : ℤ) + 1) (hu : 2 ≤ u) (hc : c ≠ 0) (hcu : IsSquare (2 * c * u)) :
    ¬ IsSquare (c * (U ℤ (4 * (n : ℤ) + 1)).eval u) :=
  not_isSquare_mul_U_four_mul_add_one_eval_of_not_isSquare_Phi_eval n (by linarith) hc hcu
    (not_isSquare_Phi_eval_of_seven_dvd_two_mul_add_one hdvd hu)

/-- For ALL `n : ℕ` with `3 ∣ 2n + 1`, `u ≥ 2`, and `c ≠ 0` with `c * u` a square,
`c * T_{2n+1}(u)` is NEVER a square! -/
theorem not_isSquare_mul_T_odd_eval_of_three_dvd_two_mul_add_one {n : ℕ} {u c : ℤ}
    (hdvd : (3 : ℤ) ∣ 2 * (n : ℤ) + 1) (hu : 2 ≤ u) (hc : c ≠ 0) (hcu : IsSquare (c * u)) :
    ¬ IsSquare (c * (T ℤ (2 * (n : ℤ) + 1)).eval u) :=
  not_isSquare_mul_T_odd_eval_of_not_isSquare_Phi_eval n (by linarith) hc hcu
    (not_isSquare_Phi_eval_of_three_dvd_two_mul_add_one hdvd hu)

/-- For ALL `n : ℕ` with `7 ∣ 2n + 1`, `u ≥ 2`, and `c ≠ 0` with `c * u` a square,
`c * T_{2n+1}(u)` is NEVER a square! -/
theorem not_isSquare_mul_T_odd_eval_of_seven_dvd_two_mul_add_one {n : ℕ} {u c : ℤ}
    (hdvd : (7 : ℤ) ∣ 2 * (n : ℤ) + 1) (hu : 2 ≤ u) (hc : c ≠ 0) (hcu : IsSquare (c * u)) :
    ¬ IsSquare (c * (T ℤ (2 * (n : ℤ) + 1)).eval u) :=
  not_isSquare_mul_T_odd_eval_of_not_isSquare_Phi_eval n (by linarith) hc hcu
    (not_isSquare_Phi_eval_of_seven_dvd_two_mul_add_one hdvd hu)

/-- If `3 ∣ 2n + 1`, then for ALL even `u ≥ 1` (`2 ∣ u`), `U_{2n}(u)` is NEVER a square. -/
theorem not_isSquare_U_two_mul_eval_of_three_dvd_two_mul_add_one_of_two_dvd {n : ℕ} {u : ℤ}
    (hdvd : 3 ∣ 2 * n + 1) (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u) :
    ¬ IsSquare ((U ℤ (2 * (n : ℤ))).eval u) := by
  have hs : ∃ s : ℕ, n = 3 * s + 1 := ⟨n / 3, by omega⟩
  rcases hs with ⟨s, rfl⟩
  have h := not_isSquare_U_six_mul_add_two_eval_of_two_dvd s hu heven
  rwa [show 6 * (s : ℤ) + 2 = 2 * ((3 * s + 1 : ℕ) : ℤ) by push_cast; ring] at h

/-- If `3 ∣ 2n + 1`, then for ALL `u ≥ 1` with `3 ∣ u + 1`, `U_{2n}(u)` is NEVER a square. -/
theorem not_isSquare_U_two_mul_eval_of_three_dvd_two_mul_add_one_of_three_dvd_add_one {n : ℕ}
    {u : ℤ} (hdvd : 3 ∣ 2 * n + 1) (hu : 1 ≤ u) (hu3 : (3 : ℤ) ∣ u + 1) :
    ¬ IsSquare ((U ℤ (2 * (n : ℤ))).eval u) := by
  have hs : ∃ s : ℕ, n = 3 * s + 1 := ⟨n / 3, by omega⟩
  rcases hs with ⟨s, rfl⟩
  have h := not_isSquare_U_six_mul_add_two_eval_of_three_dvd_add_one s hu hu3
  rwa [show 6 * (s : ℤ) + 2 = 2 * ((3 * s + 1 : ℕ) : ℤ) by push_cast; ring] at h

/-- If `3 ∣ 2n + 1`, then for ALL `u ≥ 1` with `3 ∣ u`, `U_{2n}(u)` is NEVER a square. -/
theorem not_isSquare_U_two_mul_eval_of_three_dvd_two_mul_add_one_of_three_dvd {n : ℕ} {u : ℤ}
    (hdvd : 3 ∣ 2 * n + 1) (hu : 1 ≤ u) (hu3 : (3 : ℤ) ∣ u) :
    ¬ IsSquare ((U ℤ (2 * (n : ℤ))).eval u) := by
  have hs : ∃ s : ℕ, n = 3 * s + 1 := ⟨n / 3, by omega⟩
  rcases hs with ⟨s, rfl⟩
  have h := not_isSquare_U_six_mul_add_two_eval_of_three_dvd s hu hu3
  rwa [show 6 * (s : ℤ) + 2 = 2 * ((3 * s + 1 : ℕ) : ℤ) by push_cast; ring] at h

/-- If `3 ∣ 2n + 1`, then for ALL even `u ≥ 1` (`2 ∣ u`) and `c ≠ 0` with `2 * c * u` a square,
`c * U_{4n+1}(u)` is NEVER a square. -/
theorem not_isSquare_mul_U_four_mul_add_one_eval_of_three_dvd_two_mul_add_one_of_two_dvd
    {n : ℕ} {u c : ℤ} (hdvd : 3 ∣ 2 * n + 1) (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u)
    (hc : c ≠ 0) (hcu : IsSquare (2 * c * u)) :
    ¬ IsSquare (c * (U ℤ (4 * (n : ℤ) + 1)).eval u) :=
  not_isSquare_mul_U_four_mul_add_one_eval_of_not_isSquare_U_two_mul_eval n hu hc hcu
    (not_isSquare_U_two_mul_eval_of_three_dvd_two_mul_add_one_of_two_dvd hdvd hu heven)

/-- If `3 ∣ 2n + 1`, then for ALL `u ≥ 1` with `3 ∣ u + 1` and `c ≠ 0` with `2 * c * u` a square,
`c * U_{4n+1}(u)` is NEVER a square. -/
theorem not_isSquare_mul_U_four_mul_add_one_eval_of_three_dvd_two_mul_add_one_of_three_dvd_add_one
    {n : ℕ} {u c : ℤ} (hdvd : 3 ∣ 2 * n + 1) (hu : 1 ≤ u) (hu3 : (3 : ℤ) ∣ u + 1)
    (hc : c ≠ 0) (hcu : IsSquare (2 * c * u)) :
    ¬ IsSquare (c * (U ℤ (4 * (n : ℤ) + 1)).eval u) :=
  not_isSquare_mul_U_four_mul_add_one_eval_of_not_isSquare_U_two_mul_eval n hu hc hcu
    (not_isSquare_U_two_mul_eval_of_three_dvd_two_mul_add_one_of_three_dvd_add_one hdvd hu hu3)

/-- If `3 ∣ 2n + 1`, then for ALL `u ≥ 1` with `3 ∣ u` and `c ≠ 0` with `2 * c * u` a square,
`c * U_{4n+1}(u)` is NEVER a square. -/
theorem not_isSquare_mul_U_four_mul_add_one_eval_of_three_dvd_two_mul_add_one_of_three_dvd
    {n : ℕ} {u c : ℤ} (hdvd : 3 ∣ 2 * n + 1) (hu : 1 ≤ u) (hu3 : (3 : ℤ) ∣ u)
    (hc : c ≠ 0) (hcu : IsSquare (2 * c * u)) :
    ¬ IsSquare (c * (U ℤ (4 * (n : ℤ) + 1)).eval u) :=
  not_isSquare_mul_U_four_mul_add_one_eval_of_not_isSquare_U_two_mul_eval n hu hc hcu
    (not_isSquare_U_two_mul_eval_of_three_dvd_two_mul_add_one_of_three_dvd hdvd hu hu3)

/-- For ALL `n : ℕ` with `n % 4 ≠ 0` (`4 ∤ n`), ALL even `u ≥ 1` (`2 ∣ u`),
and `c ≠ 0` with `2 * c * u` a square, `c * U_{4n+1}(u)` is NEVER a square! -/
theorem not_isSquare_mul_U_four_mul_add_one_eval_of_two_dvd_of_mod_four_ne_zero
    {n : ℕ} {u c : ℤ} (hn : n % 4 ≠ 0) (hu : 1 ≤ u) (heven : (2 : ℤ) ∣ u)
    (hc : c ≠ 0) (hcu : IsSquare (2 * c * u)) :
    ¬ IsSquare (c * (U ℤ (4 * (n : ℤ) + 1)).eval u) :=
  not_isSquare_mul_U_four_mul_add_one_eval_of_not_isSquare_U_two_mul_eval n hu hc hcu
    (not_isSquare_U_two_mul_eval_of_two_dvd_of_mod_four_ne_zero hn hu heven)

end Erdos364
