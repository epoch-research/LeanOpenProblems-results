import Submission.APProduct
import Mathlib.Data.Nat.Factorization.Root

/-!
# Power-free coefficients of arithmetic-progression terms

`Nat.floorRoot l m` divides each prime exponent of `m` by `l`, rounding down;
it is not the numerical floor of a real root. The remaining coefficient has
prime exponents equal to the remainders modulo `l`.

For a positive primitive progression whose product is an `l`th power, these
coefficients have only prime divisors below the length of the progression,
and their product is again an `l`th power. These are exact reductions and do
not assert nonexistence of such progressions or settle Erdős 672.
-/

namespace Erdos672

/-- The coefficient left after extracting the largest `l`th-power divisor of `m`
(for `0 < l` and `0 < m`). -/
def powerFreePart (l m : ℕ) : ℕ := m / (Nat.floorRoot l m) ^ l

/-- The canonical coefficient/root decomposition. The identity also holds at zero. -/
lemma eq_powerFreePart_mul_floorRoot_pow (l m : ℕ) :
    m = powerFreePart l m * (Nat.floorRoot l m) ^ l := by
  exact (Nat.div_mul_cancel Nat.floorRoot_pow_dvd).symm

/-- The extracted root of a positive number is positive when the exponent is positive. -/
lemma floorRoot_pos {l m : ℕ} (hl : 0 < l) (hm : 0 < m) :
    0 < Nat.floorRoot l m :=
  Nat.pos_of_ne_zero (Nat.floorRoot_ne_zero.mpr ⟨hl.ne', hm.ne'⟩)

/-- The power-free coefficient of a positive number is positive. -/
lemma powerFreePart_pos {l m : ℕ} (hl : 0 < l) (hm : 0 < m) :
    0 < powerFreePart l m := by
  exact Nat.div_pos (Nat.le_of_dvd hm Nat.floorRoot_pow_dvd)
    (Nat.pow_pos (floorRoot_pos hl hm))

/-- The power-free coefficient divides the original number. -/
lemma powerFreePart_dvd (l m : ℕ) : powerFreePart l m ∣ m :=
  Nat.div_dvd_of_dvd Nat.floorRoot_pow_dvd

/-- Extracting the flooring root leaves exactly the remainder of each prime exponent.
This formula holds for every `p`, even without assuming that `p` is prime. -/
lemma powerFreePart_factorization (l m p : ℕ) :
    (powerFreePart l m).factorization p = m.factorization p % l := by
  simp only [powerFreePart, Nat.factorization_div Nat.floorRoot_pow_dvd,
    Nat.factorization_pow, Nat.factorization_floorRoot, Finsupp.tsub_apply,
    Finsupp.smul_apply, Finsupp.floorDiv_apply, Nat.floorDiv_eq_div, smul_eq_mul]
  exact Nat.mod_eq_sub_mul_div.symm

/-- In particular, each prime exponent of the coefficient is strictly below `l`. -/
lemma powerFreePart_factorization_lt {l : ℕ} (hl : 0 < l) (m p : ℕ) :
    (powerFreePart l m).factorization p < l := by
  rw [powerFreePart_factorization]
  exact Nat.mod_lt _ hl

/-- In a primitive progression with perfect-power product, every prime divisor
of a power-free coefficient is smaller than the progression length. -/
lemma prime_dvd_powerFreePart_lt {n d k q l r i : ℕ} (hn : 0 < n) (hl : 0 < l)
    (hnd : n.Coprime d) (hi : i < k) (hpow : apProduct n d k = q ^ l)
    (hr : r.Prime) (hri : r ∣ powerFreePart l (n + i * d)) : r < k := by
  by_contra h
  have hkr : k ≤ r := Nat.le_of_not_gt h
  have hdiv := exponent_dvd_large_prime_factorization hn hr hkr hnd hi hpow
  have hpos := hr.factorization_pos_of_dvd
    (powerFreePart_pos hl (by omega : 0 < n + i * d)).ne' hri
  rw [powerFreePart_factorization, Nat.mod_eq_zero_of_dvd hdiv] at hpos
  omega

/-- Multiplying the canonical decompositions separates the coefficient product
from the `l`th power of the root product. -/
lemma apProduct_eq_prod_powerFreePart_mul_pow (n d k l : ℕ) :
    apProduct n d k =
      (∏ i ∈ Finset.range k, powerFreePart l (n + i * d)) *
        (∏ i ∈ Finset.range k, Nat.floorRoot l (n + i * d)) ^ l := by
  unfold apProduct
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => eq_powerFreePart_mul_floorRoot_pow l (n + i * d))

/-- The product of the extracted roots divides the root of a perfect-power AP product.
No primitivity assumption is needed. -/
lemma prod_floorRoot_dvd_of_apProduct_eq_pow {n d k q l : ℕ} (hl : 0 < l)
    (hpow : apProduct n d k = q ^ l) :
    (∏ i ∈ Finset.range k, Nat.floorRoot l (n + i * d)) ∣ q := by
  apply (Nat.pow_dvd_pow_iff hl.ne').mp
  rw [← hpow, apProduct_eq_prod_powerFreePart_mul_pow]
  exact dvd_mul_left _ _

/-- An explicit `l`th root of the product of the power-free coefficients is the
original root divided by the product of the extracted roots. Coprimality is not needed. -/
lemma prod_powerFreePart_eq_pow {n d k q l : ℕ} (hn : 0 < n) (hl : 0 < l)
    (hpow : apProduct n d k = q ^ l) :
    (∏ i ∈ Finset.range k, powerFreePart l (n + i * d)) =
      (q / ∏ i ∈ Finset.range k, Nat.floorRoot l (n + i * d)) ^ l := by
  have hroot : 0 < ∏ i ∈ Finset.range k, Nat.floorRoot l (n + i * d) :=
    Finset.prod_pos (fun i _ => floorRoot_pos hl (by omega))
  have hdiv := prod_floorRoot_dvd_of_apProduct_eq_pow hl hpow
  apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hroot)
  calc
    _ = apProduct n d k := (apProduct_eq_prod_powerFreePart_mul_pow n d k l).symm
    _ = q ^ l := hpow
    _ = ((q / ∏ i ∈ Finset.range k, Nat.floorRoot l (n + i * d)) *
        (∏ i ∈ Finset.range k, Nat.floorRoot l (n + i * d))) ^ l := by
      rw [Nat.div_mul_cancel hdiv]
    _ = _ := mul_pow _ _ _

/-- The coefficient product is a positive `l`th power. -/
lemma exists_prod_powerFreePart_eq_pow {n d k q l : ℕ} (hn : 0 < n) (hl : 0 < l)
    (hpow : apProduct n d k = q ^ l) :
    ∃ a : ℕ, 0 < a ∧ (∏ i ∈ Finset.range k, powerFreePart l (n + i * d)) = a ^ l := by
  have heq := prod_powerFreePart_eq_pow hn hl hpow
  refine ⟨_, ?_, heq⟩
  have hpos : 0 < ∏ i ∈ Finset.range k, powerFreePart l (n + i * d) :=
    Finset.prod_pos (fun i _ => powerFreePart_pos hl (by omega))
  apply Nat.pos_of_ne_zero
  intro hzero
  rw [hzero, zero_pow hl.ne'] at heq
  exact hpos.ne' heq

end Erdos672
