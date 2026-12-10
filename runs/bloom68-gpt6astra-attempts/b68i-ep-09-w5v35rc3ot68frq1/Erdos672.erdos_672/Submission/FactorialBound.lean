import Submission.PowerFree

/-!
# Factorial bounds for power-free coefficients

For a positive primitive arithmetic progression, let
`A i = powerFreePart l (n + i * d)`. If the product of these coefficients is
`b ^ l`, then `b` divides `Nat.ceilRoot l (k - 1).factorial`. This is the
prime-exponent ceiling root, not a rounded real root.

For each prime, delete an index of maximal coefficient valuation. The
remaining prime powers divide the corresponding index distances, whose
product is `j! * (k - 1 - j)!` and hence divides `(k - 1)!`. The deleted
valuation is less than `l`, giving the exact ceiling-root bound.

The final corollaries combine this bound with the perfect-power reduction
from `Submission.PowerFree`. These are necessary conditions only, not
nonexistence statements.
-/

namespace Erdos672

/-- The product of all distances to an index in a finite range. -/
lemma prod_dist_erase_range {k j : ℕ} (hj : j < k) :
    (∏ i ∈ (Finset.range k).erase j, Nat.dist i j) =
      j.factorial * (k - 1 - j).factorial := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hjk : j = k
    · subst j
      rw [Finset.range_add_one, Finset.erase_insert (Finset.notMem_range_self)]
      simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.factorial_zero, mul_one]
      calc
        (∏ i ∈ Finset.range k, Nat.dist i k) = ∏ i ∈ Finset.range k, (k - i) := by
          apply Finset.prod_congr rfl
          intro i hi
          exact Nat.dist_eq_sub_of_le (Nat.le_of_lt (Finset.mem_range.mp hi))
        _ = k.factorial := by
          rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
    · have hjlt : j < k := by omega
      rw [Finset.range_add_one, Finset.erase_insert_of_ne (Ne.symm hjk),
        Finset.prod_insert (by simp), ih hjlt,
        Nat.dist_eq_sub_of_le_right (Nat.le_of_lt hjlt)]
      have hsub : k - j = (k - 1 - j) + 1 := by omega
      simp only [Nat.add_sub_cancel]
      rw [hsub, Nat.factorial_succ]
      ac_rfl

/-- The product of distances to one index divides the factorial of the remaining length. -/
lemma prod_dist_erase_range_dvd_factorial {k j : ℕ} (hj : j < k) :
    (∏ i ∈ (Finset.range k).erase j, Nat.dist i j) ∣ (k - 1).factorial := by
  rw [prod_dist_erase_range hj]
  have hsum : j + (k - 1 - j) = k - 1 := by omega
  simpa only [hsum] using Nat.factorial_mul_factorial_dvd_factorial_add j (k - 1 - j)

/-- A common divisor of two primitive-progression terms divides their index distance. -/
lemma dvd_index_dist {n d r i j : ℕ} (hrd : r.Coprime d)
    (hi : r ∣ n + i * d) (hj : r ∣ n + j * d) : r ∣ Nat.dist i j := by
  rcases le_total i j with hij | hji
  · rw [Nat.dist_eq_sub_of_le hij]
    exact dvd_index_gap hrd hi hj
  · rw [Nat.dist_eq_sub_of_le_right hji]
    exact dvd_index_gap hrd hj hi

/-- After deleting an index of maximal `r`-valuation, the remaining coefficient
valuations are bounded by the valuation of `(k - 1)!`. -/
lemma sum_powerFreePart_factorization_erase_le_factorial {n d k l r j : ℕ}
    (hnd : n.Coprime d) (hr : r.Prime) (hj : j < k)
    (hmax : ∀ i ∈ Finset.range k,
      (powerFreePart l (n + i * d)).factorization r ≤
        (powerFreePart l (n + j * d)).factorization r) :
    (∑ i ∈ (Finset.range k).erase j,
      (powerFreePart l (n + i * d)).factorization r) ≤
        (k - 1).factorial.factorization r := by
  apply (hr.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp
  rw [← Finset.prod_pow_eq_pow_sum]
  apply dvd_trans _ (prod_dist_erase_range_dvd_factorial hj)
  apply Finset.prod_dvd_prod_of_dvd
  intro i hi
  have hi' := (Finset.mem_erase.mp hi).2
  have hdi : r ^ (powerFreePart l (n + i * d)).factorization r ∣ n + i * d :=
    (Nat.ordProj_dvd _ _).trans (powerFreePart_dvd _ _)
  have hdj : r ^ (powerFreePart l (n + i * d)).factorization r ∣ n + j * d :=
    (pow_dvd_pow r (hmax i hi')).trans
      ((Nat.ordProj_dvd _ _).trans (powerFreePart_dvd _ _))
  exact dvd_index_dist ((apTerm_coprime hnd i).of_dvd_left hdi) hdi hdj

/-- The total `r`-valuation of the coefficient product is at most `l - 1`
plus the `r`-valuation of `(k - 1)!`. -/
lemma sum_powerFreePart_factorization_le_factorial_add {n d k l r : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hnd : n.Coprime d) (hr : r.Prime) :
    (∑ i ∈ Finset.range k, (powerFreePart l (n + i * d)).factorization r) ≤
      l - 1 + (k - 1).factorial.factorization r := by
  obtain ⟨j, hj, hmax⟩ := (Finset.range k).exists_max_image
    (fun i => (powerFreePart l (n + i * d)).factorization r)
    ⟨0, Finset.mem_range.mpr hk⟩
  have hsum := sum_powerFreePart_factorization_erase_le_factorial hnd hr
    (Finset.mem_range.mp hj) hmax
  have hjbound := powerFreePart_factorization_lt hl (n + j * d) r
  rw [← Finset.add_sum_erase _ _ hj]
  omega

/-- Any `l`th root of the power-free coefficient product divides the ceiling root
of `(k - 1)!`. The perfect-power hypothesis on the original AP product is not
needed once the coefficient product is already known to be `b ^ l`. -/
lemma prod_powerFreePart_root_dvd_ceilRoot_factorial {n d k l b : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hl : 0 < l) (hnd : n.Coprime d)
    (hb : (∏ i ∈ Finset.range k, powerFreePart l (n + i * d)) = b ^ l) :
    b ∣ Nat.ceilRoot l (k - 1).factorial := by
  have hpos : 0 < ∏ i ∈ Finset.range k, powerFreePart l (n + i * d) :=
    Finset.prod_pos (fun i _ => powerFreePart_pos hl (by omega))
  have hb0 : b ≠ 0 := by
    intro hb0
    rw [hb0, zero_pow hl.ne'] at hb
    exact hpos.ne' hb
  apply (Nat.factorization_prime_le_iff_dvd hb0
    (Nat.ceilRoot_ne_zero.mpr ⟨hl.ne', Nat.factorial_ne_zero _⟩)).mp
  intro r hr
  rw [Nat.factorization_ceilRoot, Finsupp.ceilDiv_apply, Nat.ceilDiv_eq_add_pred_div]
  apply (Nat.le_div_iff_mul_le hl).mpr
  have hval : (∑ i ∈ Finset.range k,
      (powerFreePart l (n + i * d)).factorization r) = l * b.factorization r := by
    rw [← Nat.factorization_prod_apply
      (fun i _ => (powerFreePart_pos hl (by omega : 0 < n + i * d)).ne'), hb,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hbound := sum_powerFreePart_factorization_le_factorial_add hk hl hnd hr
  rw [hval] at hbound
  calc
    b.factorization r * l = l * b.factorization r := Nat.mul_comm _ _
    _ ≤ l - 1 + (k - 1).factorial.factorization r := hbound
    _ = (k - 1).factorial.factorization r + l - 1 := by omega

/-- The explicit coefficient root from the perfect-power AP reduction satisfies
the factorial ceiling-root bound. -/
lemma div_prod_floorRoot_dvd_ceilRoot_factorial {n d k q l : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hl : 0 < l) (hnd : n.Coprime d)
    (hpow : apProduct n d k = q ^ l) :
    (q / ∏ i ∈ Finset.range k, Nat.floorRoot l (n + i * d)) ∣
      Nat.ceilRoot l (k - 1).factorial := by
  exact prod_powerFreePart_root_dvd_ceilRoot_factorial hn hk hl hnd
    (prod_powerFreePart_eq_pow hn hl hpow)

/-- A perfect-power AP product has a positive coefficient root dividing the
ceiling root of `(k - 1)!`. -/
lemma exists_prod_powerFreePart_eq_pow_dvd_ceilRoot_factorial {n d k q l : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hl : 0 < l) (hnd : n.Coprime d)
    (hpow : apProduct n d k = q ^ l) :
    ∃ b : ℕ, 0 < b ∧
      (∏ i ∈ Finset.range k, powerFreePart l (n + i * d)) = b ^ l ∧
      b ∣ Nat.ceilRoot l (k - 1).factorial := by
  obtain ⟨b, hbpos, hb⟩ := exists_prod_powerFreePart_eq_pow hn hl hpow
  exact ⟨b, hbpos, hb, prod_powerFreePart_root_dvd_ceilRoot_factorial hn hk hl hnd hb⟩

end Erdos672
