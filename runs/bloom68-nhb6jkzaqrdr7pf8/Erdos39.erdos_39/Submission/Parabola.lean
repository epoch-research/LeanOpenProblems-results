import FormalConjecturesUtil
import Submission.NoCarry

/-!
# Algebraic Parabola Sidon Lemmas (Prime-Modulus and 3-adic Valuations)
-/

namespace Erdos39

/-- Fundamental polynomial polarization identity for quadratic Sidon sets:
if `x + y = x' + y'`, then `(x^2 + y^2) - (x'^2 + y'^2) = 2 * (x - x') * (x - y')`. -/
lemma sq_add_sq_sub_eq_mul {x y x' y' : ℤ} (hsum : x + y = x' + y') :
    (x ^ 2 + y ^ 2) - (x' ^ 2 + y' ^ 2) = 2 * (x - x') * (x - y') := by
  have hy : y = x' + y' - x := by linarith
  subst hy
  ring

/-- Prime-modulus parabola Sidon lemma (same-level and shared-prime cross-level):
If `P` is a prime with `2 < P`, and `0 ≤ x, y, x', y' < P` satisfy
`x + y = x' + y'` and `(x^2 % P) + (y^2 % P) = (x'^2 % P) + (y'^2 % P)`,
then `x = x'` or `x = y'`. -/
theorem parabola_mod_prime_sidon {P x y x' y' : ℕ} (hP : Nat.Prime P) (hP2 : 2 < P)
    (_hx : x < P) (hx' : x' < P) (hy' : y' < P)
    (hsum : x + y = x' + y')
    (hsq : x ^ 2 % P + y ^ 2 % P = x' ^ 2 % P + y' ^ 2 % P) :
    x = x' ∨ x = y' := by
  have hmod : (x ^ 2 + y ^ 2) % P = (x' ^ 2 + y' ^ 2) % P := by
    rw [Nat.add_mod, hsq, ← Nat.add_mod]
  have hdvdZ : (P : ℤ) ∣ ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) - ((x' : ℤ) ^ 2 + (y' : ℤ) ^ 2) := by
    have hmodZ : ((x ^ 2 + y ^ 2 : ℕ) : ℤ) ≡ ((x' ^ 2 + y' ^ 2 : ℕ) : ℤ) [ZMOD (P : ℤ)] := by
      exact (Int.natCast_modEq_iff).mpr hmod
    simpa [ Nat.cast_add, Nat.cast_pow ] using hmodZ.symm.dvd
  have hsumZ : (x : ℤ) + (y : ℤ) = (x' : ℤ) + (y' : ℤ) := by exact_mod_cast hsum
  rw [sq_add_sq_sub_eq_mul hsumZ] at hdvdZ
  have hPrimeZ : Prime (P : ℤ) := Nat.prime_iff_prime_int.mp hP
  have hdvd12 : (P : ℤ) ∣ 2 * ((x : ℤ) - (x' : ℤ)) ∨ (P : ℤ) ∣ ((x : ℤ) - (y' : ℤ)) :=
    hPrimeZ.dvd_or_dvd hdvdZ
  rcases hdvd12 with hdvd1 | hdvd2
  · rcases hPrimeZ.dvd_or_dvd hdvd1 with hdvd2_P | hdvd_xx'
    · exfalso
      have hle : (P : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) hdvd2_P
      omega
    · left
      have hlt : ((x : ℤ) - (x' : ℤ)).natAbs < P := by omega
      have hzero : ((x : ℤ) - (x' : ℤ)).natAbs = 0 :=
        Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.mp hdvd_xx') hlt
      omega
  · right
    have hlt : ((x : ℤ) - (y' : ℤ)).natAbs < P := by omega
    have hzero : ((x : ℤ) - (y' : ℤ)).natAbs = 0 :=
      Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.mp hdvd2) hlt
    omega

/-- Shared-prime cross-level collision elimination (Theorem C):
If `x ≥ M_j > y'`, then `x = y'` is impossible, so `parabola_mod_prime_sidon`
forces `x = x'` and `y = y'`. -/
theorem parabola_mod_prime_cross_level {P x y x' y' Mj : ℕ} (hP : Nat.Prime P) (hP2 : 2 < P)
    (hx : x < P) (hx' : x' < P) (hy' : y' < Mj) (hx_ge : Mj ≤ x)
    (hsum : x + y = x' + y')
    (hsq : x ^ 2 % P + y ^ 2 % P = x' ^ 2 % P + y' ^ 2 % P) :
    x = x' ∧ y = y' := by
  have hor := parabola_mod_prime_sidon hP hP2 hx hx' (lt_of_lt_of_le hy' (le_trans hx_ge (le_of_lt hx))) hsum hsq
  rcases hor with rfl | rfl
  · exact ⟨rfl, by omega⟩
  · omega

/-- Cross-level pair uniqueness modulo `P_k` (Way 2 / Theorem 35.2):
For fixed `(v, v')` with `d = x_u - x_u' = x_tilde - x_tilde' ≠ 0`, at most one pair
`(x_u, x_u')` can satisfy `W_k(x_u) - W_k(x_u') = ΔW`. -/
theorem parabola_cross_level_unique {P xu xu' xtu xtu' wv wv' : ℕ} (hP : Nat.Prime P) (hP2 : 2 < P)
    (hxu : xu < P / 2) (_hxu' : xu' < P / 2) (hxtu : xtu < P / 2) (hxtu' : xtu' < P / 2)
    (hd_ne : xu ≠ xu')
    (hd_eq : (xu : ℤ) - (xu' : ℤ) = (xtu : ℤ) - (xtu' : ℤ))
    (hw1 : xu ^ 2 % P + wv = xu' ^ 2 % P + wv')
    (hw2 : xtu ^ 2 % P + wv = xtu' ^ 2 % P + wv') :
    xu = xtu ∧ xu' = xtu' := by
  have h1 : xu ^ 2 % P + xtu' ^ 2 % P + wv = xtu ^ 2 % P + xu' ^ 2 % P + wv := by omega
  have h2 : xu ^ 2 % P + xtu' ^ 2 % P = xtu ^ 2 % P + xu' ^ 2 % P := by omega
  have hsum : xu + xtu' = xtu + xu' := by omega
  have hor := parabola_mod_prime_sidon hP hP2 (by omega) (by omega) (by omega) hsum h2
  rcases hor with rfl | h_eq
  · exact ⟨rfl, by omega⟩
  · exfalso
    omega

/-- Dead-Zone Annihilation Lemma (Theorem 44):
If `Pj ≤ A - B ≤ Pk - Pj`, then `|A % Pk - B % Pk| ≥ Pj`, so `A % Pk - B % Pk = wv' - wv`
is impossible for any `0 ≤ wv, wv' < Pj`. -/
theorem dead_zone_no_collision {Pk Pj A B wv wv' : ℕ}
    (hlo : Pj ≤ A - B) (hAB : B ≤ A) (hhi : A - B ≤ Pk - Pj) (hPj_le : Pj ≤ Pk)
    (hwv : wv < Pj) (hwv' : wv' < Pj) :
    A % Pk + wv ≠ B % Pk + wv' := by
  intro heq
  have hdivA := Nat.div_add_mod A Pk
  have hdivB := Nat.div_add_mod B Pk
  have hremA : A % Pk < Pk := Nat.mod_lt A (by omega)
  have hremB : B % Pk < Pk := Nat.mod_lt B (by omega)
  have hq_le : B / Pk ≤ A / Pk := Nat.div_le_div_right hAB
  have hq : A / Pk = B / Pk ∨ A / Pk ≥ B / Pk + 1 := by omega
  rcases hq with hq_eq | hq_ge
  · have h1 : Pk * (A / Pk) = Pk * (B / Pk) := by rw [hq_eq]
    omega
  · have h2 : Pk * (A / Pk) ≥ Pk * (B / Pk) + Pk := by nlinarith
    omega

/-- 3-adic Coprime-Unit Cross-Level Lemma (Theorem 50):
If `3^N` divides `D * (3 * K - 2)` where `|D| < 3^N`, then `D = 0`. -/
theorem three_adic_unit_eq_zero {N : ℕ} {D K : ℤ}
    (hD : D.natAbs < 3 ^ N)
    (hdvd : (3 ^ N : ℤ) ∣ D * (3 * K - 2)) :
    D = 0 := by
  have hcop3 : IsCoprime (3 : ℤ) (3 * K - 2) := by
    refine ⟨1 - K, 1, ?_⟩
    ring
  have hcopN : IsCoprime ((3 : ℤ) ^ N) (3 * K - 2) := hcop3.pow_left
  have hdvdD : ((3 : ℤ) ^ N) ∣ D := hcopN.dvd_of_dvd_mul_right hdvd
  have hdvdNat : 3 ^ N ∣ D.natAbs := by
    have hcast : ((3 ^ N : ℕ) : ℤ) ∣ D := by simpa using hdvdD
    exact Int.natCast_dvd.mp hcast
  have hzero : D.natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvdNat hD
  exact Int.natAbs_eq_zero.mp hzero

/-- Coprime Multiplier Digit Uniqueness Lemma (Step C of Theorem 41):
If `IsCoprime a b` with `0 < a`, and `y₁, y₂ < a`, then
`a * x₁ - b * y₁ = a * x₂ - b * y₂` implies `x₁ = x₂ ∧ y₁ = y₂`. -/
theorem coprime_linear_comb_inj {a b x₁ x₂ y₁ y₂ : ℕ}
    (hcop : Nat.Coprime a b) (ha : 0 < a) (hy₁ : y₁ < a) (hy₂ : y₂ < a)
    (heq : (a : ℤ) * (x₁ : ℤ) - (b : ℤ) * (y₁ : ℤ) = (a : ℤ) * (x₂ : ℤ) - (b : ℤ) * (y₂ : ℤ)) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hy_eq : y₁ = y₂ := by
    rcases le_or_gt y₁ y₂ with hle | hgt
    · have hsub : a * (x₂ - x₁) = b * (y₂ - y₁) := by
        have h1 : (a : ℤ) * ((x₂ : ℤ) - (x₁ : ℤ)) = (b : ℤ) * ((y₂ : ℤ) - (y₁ : ℤ)) := by linarith
        have hx_le : x₁ ≤ x₂ := by nlinarith
        exact_mod_cast h1
      have hdvd : a ∣ b * (y₂ - y₁) := ⟨x₂ - x₁, hsub.symm⟩
      have hdvd_y : a ∣ (y₂ - y₁) := hcop.dvd_of_dvd_mul_left hdvd
      have hlt : y₂ - y₁ < a := by omega
      have hzero : y₂ - y₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_y hlt
      omega
    · have hsub : a * (x₁ - x₂) = b * (y₁ - y₂) := by
        have h1 : (a : ℤ) * ((x₁ : ℤ) - (x₂ : ℤ)) = (b : ℤ) * ((y₁ : ℤ) - (y₂ : ℤ)) := by linarith
        have hx_le : x₂ ≤ x₁ := by nlinarith
        have hy_le : y₂ ≤ y₁ := le_of_lt hgt
        exact_mod_cast h1
      have hdvd : a ∣ b * (y₁ - y₂) := ⟨x₁ - x₂, hsub.symm⟩
      have hdvd_y : a ∣ (y₁ - y₂) := hcop.dvd_of_dvd_mul_left hdvd
      have hlt : y₁ - y₂ < a := by omega
      have hzero : y₁ - y₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_y hlt
      omega
  subst hy_eq
  refine ⟨?_, rfl⟩
  have hax : (a : ℤ) * (x₁ : ℤ) = (a : ℤ) * (x₂ : ℤ) := by linarith
  nlinarith

/-- Quotient Uniqueness Modulo `d` (Step B of Theorem 41):
If `Nat.Coprime P d` and `q₁, q₂ < d` satisfy `d ∣ P * q₁ - P * q₂`, then `q₁ = q₂`. -/
theorem quotient_unique_of_coprime {P d q₁ q₂ : ℕ}
    (hcop : Nat.Coprime P d) (hq₁ : q₁ < d) (hq₂ : q₂ < d)
    (hdvd : (d : ℤ) ∣ (P : ℤ) * (q₁ : ℤ) - (P : ℤ) * (q₂ : ℤ)) :
    q₁ = q₂ := by
  rcases le_or_gt q₁ q₂ with hle | hgt
  · have hdvdNat : d ∣ P * (q₂ - q₁) := by
      have hneg : (d : ℤ) ∣ -((P : ℤ) * (q₁ : ℤ) - (P : ℤ) * (q₂ : ℤ)) := dvd_neg.mpr hdvd
      have heq : -((P : ℤ) * (q₁ : ℤ) - (P : ℤ) * (q₂ : ℤ)) = ((P * (q₂ - q₁) : ℕ) : ℤ) := by
        push_cast [hle]
        ring
      rw [heq] at hneg
      exact Int.natCast_dvd.mp hneg
    have hdvd_q : d ∣ (q₂ - q₁) := hcop.symm.dvd_of_dvd_mul_left hdvdNat
    have hzero : q₂ - q₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_q (by omega)
    omega
  · have hdvdNat : d ∣ P * (q₁ - q₂) := by
      have hle' : q₂ ≤ q₁ := le_of_lt hgt
      have heq : (P : ℤ) * (q₁ : ℤ) - (P : ℤ) * (q₂ : ℤ) = ((P * (q₁ - q₂) : ℕ) : ℤ) := by
        push_cast [hle']
        ring
      rw [heq] at hdvd
      exact Int.natCast_dvd.mp hdvd
    have hdvd_q : d ∣ (q₁ - q₂) := hcop.symm.dvd_of_dvd_mul_left hdvdNat
    have hzero : q₁ - q₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_q (by omega)
    omega

/-- Step A Uniqueness Lemma (Nearest Integer / Euclidean Step Separation):
If `2 * |q₁ * R - T| < R` and `2 * |q₂ * R - T| < R`, then `q₁ = q₂`. -/
theorem quotient_unique_of_close {R q₁ q₂ T : ℤ}
    (h₁ : 2 * |q₁ * R - T| < R) (h₂ : 2 * |q₂ * R - T| < R) :
    q₁ = q₂ := by
  have hR : 0 < R := by
    have : 0 ≤ |q₁ * R - T| := abs_nonneg _
    linarith
  have hdiff : |(q₁ - q₂) * R| < R := by
    have heq : (q₁ - q₂) * R = (q₁ * R - T) - (q₂ * R - T) := by ring
    rw [heq]
    have htri := abs_sub (q₁ * R - T) (q₂ * R - T)
    linarith
  rw [abs_mul, abs_of_pos hR] at hdiff
  have hlt1 : |q₁ - q₂| < 1 := by
    by_contra hge
    have hge1 : 1 ≤ |q₁ - q₂| := by omega
    nlinarith
  have hnonneg : 0 ≤ |q₁ - q₂| := abs_nonneg _
  have hzero : |q₁ - q₂| = 0 := by omega
  have hsub : q₁ - q₂ = 0 := abs_eq_zero.mp hzero
  omega

end Erdos39
