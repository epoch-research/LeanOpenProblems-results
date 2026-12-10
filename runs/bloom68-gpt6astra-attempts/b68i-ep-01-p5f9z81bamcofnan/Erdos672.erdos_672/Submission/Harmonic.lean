import Submission.FourSquare
import Submission.Valuations

/-!
# Harmonic four-term obstructions

Four selected terms can be multiplied by positive rational weights to form a
new arithmetic progression. Its difference need not be positive, and can even
vanish. The results below explicitly retain the nonvanishing condition and
use reversal for a negative difference.
-/

namespace Erdos672Harmonic

/-- Reversing the order permits any nonzero common difference, provided both
endpoints are positive. -/
theorem four_factors_ne_square_of_ne_zero (N D Q : ℚ)
    (hN : 0 < N) (hE : 0 < N + 3 * D) (hD : D ≠ 0) :
    N * (N + D) * (N + 2 * D) * (N + 3 * D) ≠ Q ^ 2 := by
  rcases lt_or_gt_of_ne hD with hneg | hpos
  · intro heq
    apply Erdos672FourSquare.four_factors_ne_square_rat (N + 3 * D) (-D) Q
      hE (neg_pos.mpr hneg)
    calc
      (N + 3 * D) * (N + 3 * D + -D) * (N + 3 * D + 2 * -D) *
          (N + 3 * D + 3 * -D) =
          N * (N + D) * (N + 2 * D) * (N + 3 * D) := by ring
      _ = Q ^ 2 := heq
  · exact Erdos672FourSquare.four_factors_ne_square_rat N D Q hN hpos

/-- The positive harmonic weights have squareclass `x*z`. This statement
uses rational gaps, so it also applies to fractional-linear extractions. -/
theorem harmonic_product_ne_square (n d a x y z Q : ℚ)
    (hn : 0 < n) (hd : 0 < d) (ha : 0 ≤ a)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hh : z * (3 * x - y) = y * (x + y))
    (hD : (x - y) * (n + a * d) + x * (x + y) * d ≠ 0) :
    x * z * ((n + a * d) * (n + (a + x) * d) *
      (n + (a + x + y) * d) * (n + (a + x + y + z) * d)) ≠ Q ^ 2 := by
  have hw : 0 < 3 * x - y := by
    have hp : 0 < z * (3 * x - y) := by rw [hh]; positivity
    exact (mul_pos_iff_of_pos_left hz).mp hp
  let N := 2 * y * (n + a * d)
  let D := (x - y) * (n + a * d) + x * (x + y) * d
  have h1 : N + D = (x + y) * (n + (a + x) * d) := by dsimp [N, D]; ring
  have h2 : N + 2 * D = 2 * x * (n + (a + x + y) * d) := by
    dsimp [N, D]; ring
  have h3 : N + 3 * D = (3 * x - y) * (n + (a + x + y + z) * d) := by
    dsimp [N, D]
    linear_combination -d * hh
  have hN : 0 < N := by dsimp [N]; positivity
  have hE : 0 < N + 3 * D := by rw [h3]; positivity
  intro heq
  apply four_factors_ne_square_of_ne_zero N D (2 * (3 * x - y) * Q) hN hE hD
  rw [h1, h2, h3]
  have hm : (2 * y) * (x + y) * (2 * x) * (3 * x - y) =
      (2 * (3 * x - y)) ^ 2 * (x * z) := by
    linear_combination -4 * x * (3 * x - y) * hh
  calc
    N * ((x + y) * (n + (a + x) * d)) *
        (2 * x * (n + (a + x + y) * d)) *
        ((3 * x - y) * (n + (a + x + y + z) * d)) =
      ((2 * y) * (x + y) * (2 * x) * (3 * x - y)) *
        ((n + a * d) * (n + (a + x) * d) *
          (n + (a + x + y) * d) * (n + (a + x + y + z) * d)) := by
      dsimp [N]; ring
    _ = (2 * (3 * x - y)) ^ 2 * (x * z *
        ((n + a * d) * (n + (a + x) * d) *
          (n + (a + x + y) * d) * (n + (a + x + y + z) * d))) := by
      rw [hm]; ring
    _ = (2 * (3 * x - y) * Q) ^ 2 := by rw [heq]; ring

/-- A useful sufficient condition for nonconstancy is `y ≤ x`. -/
theorem harmonic_product_ne_square_of_le (n d a x y z Q : ℚ)
    (hn : 0 < n) (hd : 0 < d) (ha : 0 ≤ a)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hh : z * (3 * x - y) = y * (x + y)) (hyx : y ≤ x) :
    x * z * ((n + a * d) * (n + (a + x) * d) *
      (n + (a + x + y) * d) * (n + (a + x + y + z) * d)) ≠ Q ^ 2 := by
  apply harmonic_product_ne_square n d a x y z Q hn hd ha hx hy hz hh
  have hnon : 0 ≤ (x - y) * (n + a * d) := by positivity
  have hpos : 0 < x * (x + y) * d := by positivity
  exact ne_of_gt (add_pos_of_nonneg_of_pos hnon hpos)

/-- The cross-ratio equation in terms of four ordered indices. -/
theorem harmonic_indices_ne_square (n d a b c e Q : ℚ)
    (hn : 0 < n) (hd : 0 < d) (ha : 0 ≤ a)
    (hab : a < b) (hbc : b < c) (hce : c < e)
    (hh : 3 * (c - a) * (e - b) = 4 * (c - b) * (e - a))
    (hD : (b - a - (c - b)) * (n + a * d) + (b - a) * (c - a) * d ≠ 0) :
    (b - a) * (e - c) * ((n + a * d) * (n + b * d) *
      (n + c * d) * (n + e * d)) ≠ Q ^ 2 := by
  have h := harmonic_product_ne_square n d a (b - a) (c - b) (e - c) Q
    hn hd ha (sub_pos.mpr hab) (sub_pos.mpr hbc) (sub_pos.mpr hce)
  have hgap : (e - c) * (3 * (b - a) - (c - b)) =
      (c - b) * ((b - a) + (c - b)) := by linear_combination hh
  convert h hgap (by convert hD using 1; ring) using 1; ring

/-- Natural-number version with a subtraction-free cross-ratio equation.
Nonconstancy is expressed by inequality of the first two weighted terms. -/
theorem harmonic_product_ne_square_nat (n d a x y z Q : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hh : 3 * (x + y) * (y + z) = 4 * y * (x + y + z))
    (hD : (2 * y) * (n + a * d) ≠ (x + y) * (n + (a + x) * d)) :
    x * z * ((n + a * d) * (n + (a + x) * d) *
      (n + (a + x + y) * d) * (n + (a + x + y + z) * d)) ≠ Q ^ 2 := by
  have hhr : (z : ℚ) * (3 * x - y) = (y : ℚ) * (x + y) := by
    have hh' : (3 : ℚ) * (x + y) * (y + z) = 4 * y * (x + y + z) := by
      exact_mod_cast hh
    linear_combination hh'
  have hDr : ((x : ℚ) - y) * (n + (a : ℚ) * d) + x * ((x : ℚ) + y) * d ≠ 0 := by
    intro hz'
    apply hD
    have hr : (2 * (y : ℚ)) * (n + (a : ℚ) * d) =
        ((x : ℚ) + y) * (n + ((a : ℚ) + x) * d) := by linear_combination -hz'
    exact_mod_cast hr
  intro heq
  apply harmonic_product_ne_square (n : ℚ) d a x y z Q
    (by exact_mod_cast hn) (by exact_mod_cast hd) (by positivity)
    (by exact_mod_cast hx) (by exact_mod_cast hy) (by exact_mod_cast hz) hhr hDr
  exact_mod_cast heq

/-- A positive natural nonsquare has an odd valuation at some prime. -/
theorem exists_prime_odd_factorization {M : ℕ} (hM : 0 < M)
    (hns : ∀ Q : ℕ, M ≠ Q ^ 2) :
    ∃ p : ℕ, p.Prime ∧ M.factorization p % 2 = 1 := by
  classical
  by_contra! h
  have hzero (p : ℕ) : M.factorization p % 2 = 0 := by
    by_cases hp : p.Prime
    · have hlt := Nat.mod_lt (M.factorization p) (by decide : 0 < 2)
      have hne := h p hp
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime M hp]
  have hr : Erdos672Valuations.powerResidue 2 M = 1 := by
    apply Nat.eq_of_factorization_eq
      (ne_of_gt (Erdos672Valuations.powerResidue_pos 2 M)) one_ne_zero
    intro p
    rw [Erdos672Valuations.factorization_powerResidue, hzero]
    simp
  have heq := Erdos672Valuations.eq_powerResidue_mul_powerQuotient_pow hM 2
  rw [hr, one_mul] at heq
  exact hns _ heq

/-- Every nonconstant harmonic extraction of a hypothetical square-product
progression is obstructed at a prime smaller than the original length.
This is the finite prime-row constraint, with no assumption that the anchors
at different primes coincide. -/
theorem harmonic_small_prime_obstruction {n d k q a x y z : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hnd : n.gcd d = 1)
    (heq : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ 2)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hb : a + x + y + z < k)
    (hh : 3 * (x + y) * (y + z) = 4 * y * (x + y + z))
    (hD : (2 * y) * (n + a * d) ≠ (x + y) * (n + (a + x) * d)) :
    ∃ p : ℕ, p.Prime ∧ p < k ∧
      (x.factorization p + z.factorization p +
        (n + a * d).factorization p + (n + (a + x) * d).factorization p +
        (n + (a + x + y) * d).factorization p +
        (n + (a + x + y + z) * d).factorization p) % 2 = 1 := by
  let M := x * z * ((n + a * d) * (n + (a + x) * d) *
    (n + (a + x + y) * d) * (n + (a + x + y + z) * d))
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨p, hp, hpodd⟩ := exists_prime_odd_factorization hM
    (harmonic_product_ne_square_nat n d a x y z · hn hd hx hy hz hh hD)
  have hMf : M.factorization p =
      x.factorization p + z.factorization p +
        (n + a * d).factorization p + (n + (a + x) * d).factorization p +
        (n + (a + x + y) * d).factorization p +
        (n + (a + x + y + z) * d).factorization p := by
    dsimp [M]
    simp (disch := positivity) only [Nat.factorization_mul, Finsupp.add_apply]
    omega
  rw [hMf] at hpodd
  refine ⟨p, hp, ?_, hpodd⟩
  by_contra hpk
  have hkp : k ≤ p := by omega
  have hv (i : ℕ) (hi : i < k) : (n + i * d).factorization p % 2 = 0 :=
    Nat.mod_eq_zero_of_dvd
      (Erdos672Valuations.large_prime_factorization_dvd hn hnd heq hkp hi)
  have hx0 := Nat.factorization_eq_zero_of_lt (show x < p by omega)
  have hz0 := Nat.factorization_eq_zero_of_lt (show z < p by omega)
  have ha0 := hv a (by omega)
  have hb0 := hv (a + x) (by omega)
  have hc0 := hv (a + x + y) (by omega)
  have he0 := hv (a + x + y + z) hb
  rw [hx0, hz0] at hpodd
  omega

end Erdos672Harmonic
