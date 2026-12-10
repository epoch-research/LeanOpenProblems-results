import Submission.FactorialBound

/-!
# A sharpened necessary factorial bound for square products

For a positive primitive progression whose power-free coefficient product is a
square, that product divides `(k - 1)! * powerFreePart 2 ((k - 1)!)`.
The multiplier retains exactly the odd prime valuations of the factorial.
This is a necessary condition only, not a nonexistence result for Erdős 672.
-/

namespace Erdos672

/-- Squaring the prime-exponent ceiling root adds the squarefree part of `m`.
Here `Nat.ceilRoot` is not the ceiling of the numerical square root. -/
lemma ceilRoot_two_sq_eq_mul_powerFreePart {m : ℕ} (hm : 0 < m) :
    Nat.ceilRoot 2 m ^ 2 = m * powerFreePart 2 m := by
  have hc : Nat.ceilRoot 2 m ≠ 0 :=
    Nat.ceilRoot_ne_zero.mpr ⟨by decide, hm.ne'⟩
  have hp : powerFreePart 2 m ≠ 0 := (powerFreePart_pos (by decide) hm).ne'
  apply Nat.eq_of_factorization_eq (pow_ne_zero _ hc) (mul_ne_zero hm.ne' hp)
  intro p
  simp only [Nat.factorization_pow, Nat.factorization_ceilRoot,
    Finsupp.smul_apply, Finsupp.ceilDiv_apply, smul_eq_mul,
    Nat.ceilDiv_eq_add_pred_div, Nat.factorization_mul hm.ne' hp,
    Finsupp.add_apply, powerFreePart_factorization]
  omega

/-- If the power-free coefficient product is a square, it divides the factorial
multiplied by its squarefree part. No square hypothesis on the AP product is needed. -/
lemma prod_powerFreePart_two_dvd_factorial_mul_powerFreePart {n d k b : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hnd : n.Coprime d)
    (hb : (∏ i ∈ Finset.range k, powerFreePart 2 (n + i * d)) = b ^ 2) :
    (∏ i ∈ Finset.range k, powerFreePart 2 (n + i * d)) ∣
      (k - 1).factorial * powerFreePart 2 (k - 1).factorial := by
  rw [hb, ← ceilRoot_two_sq_eq_mul_powerFreePart (Nat.factorial_pos _)]
  exact pow_dvd_pow_of_dvd
    (prod_powerFreePart_root_dvd_ceilRoot_factorial hn hk (by decide) hnd hb) 2

/-- The sharpened necessary bound from an actual square AP product, with all
positivity and primitivity hypotheses explicit. -/
lemma prod_powerFreePart_two_dvd_factorial_mul_powerFreePart_of_apProduct_eq_sq
    {n d k q : ℕ} (hn : 0 < n) (hk : 0 < k) (hnd : n.Coprime d)
    (hpow : apProduct n d k = q ^ 2) :
    (∏ i ∈ Finset.range k, powerFreePart 2 (n + i * d)) ∣
      (k - 1).factorial * powerFreePart 2 (k - 1).factorial := by
  exact prod_powerFreePart_two_dvd_factorial_mul_powerFreePart hn hk hnd
    (prod_powerFreePart_eq_pow hn (by decide) hpow)

end Erdos672
