/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import FormalConjecturesUtil

/-!
# An integral rational product gives a prime-power tail bound

This file is independent of matrices.  The main theorem `tail_bound_filtered`
turns the integrality, positivity, upper bound, and pairwise valuations of a
rational product into `(p ^ e) ^ (n - 1) ≤ H ^ (r - 1)`.  The theorem
`tail_bound` accepts the equivalent double product written with `if`.
-/

open scoped BigOperators

namespace Erdos126TailVal

/-- The valuation of a finite product of nonzero rationals is the sum of the valuations. -/
lemma padicValRat_prod {p : ℕ} [Fact p.Prime] {ι : Type*}
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hfi : f i ≠ 0 := hf i (Finset.mem_insert_self i s)
      have hfs : ∀ j ∈ s, f j ≠ 0 := fun j hj => hf j (Finset.mem_insert_of_mem hj)
      rw [Finset.prod_insert hi, Finset.sum_insert hi,
        padicValRat.mul hfi (Finset.prod_ne_zero_iff.mpr hfs), ih hfs]

/-- Each strict pair contributes two, giving `n * (n - 1)` in total. -/
lemma sum_two_strict_pairs (n : ℕ) :
    (∑ i : Fin n, ∑ _j ∈ Finset.univ.filter (fun j => i < j), (2 : ℤ)) =
      (n * (n - 1) : ℕ) := by
  have hcount : 2 * n.choose 2 = n * (n - 1) := by
    simpa [Nat.descFactorial_succ, Nat.mul_comm] using
      (Nat.descFactorial_eq_factorial_mul_choose n 2).symm
  calc
    _ = ∑ ij ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun ij : Fin n × Fin n => ij.1 < ij.2), (2 : ℤ) := by
      simp only [Finset.sum_filter, Finset.sum_product]
    _ = (n.choose 2 : ℤ) * 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product_filter_lt,
        Finset.card_univ, Fintype.card_fin]
    _ = (n * (n - 1) : ℕ) := by
      exact_mod_cast (by simpa [Nat.mul_comm] using hcount)

/-- A positive integral rational with valuation at least `k` is at least `p ^ k`. -/
lemma prime_power_le_rat {p k : ℕ} {d : ℚ} (hp : p.Prime)
    (hd_int : d.den = 1) (hd_pos : 0 < d)
    (hval : (k : ℤ) ≤ padicValRat p d) : (p : ℚ) ^ k ≤ d := by
  let : Fact p.Prime := ⟨hp⟩
  have hD : (d.num.toNat : ℚ) = d := by
    calc
      (d.num.toNat : ℚ) = (d.num : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hd_pos.le)
      _ = d := Rat.coe_int_num_of_den_eq_one hd_int
  have hDpos : 0 < d.num.toNat := by
    exact_mod_cast (show (0 : ℚ) < d.num.toNat by rw [hD]; exact hd_pos)
  have hk : k ≤ padicValNat p d.num.toNat := by
    rw [← hD, padicValRat.of_nat] at hval
    exact_mod_cast hval
  have hdvd : p ^ k ∣ d.num.toNat :=
    (padicValNat_dvd_iff_le (ne_of_gt hDpos)).mpr hk
  have hb : p ^ k ≤ d.num.toNat := Nat.le_of_dvd hDpos hdvd
  rw [← hD]
  exact_mod_cast hb

/-- The squared strict-pair product has valuation at least `n * (n - 1) * e`. -/
lemma valuation_lower_bound_filtered {n p e Q : ℕ}
    {a : Fin n → Fin n → ℚ} {d : ℚ}
    (hp : p.Prime) (hQ : 0 < Q) (hpQ : ¬p ∣ Q)
    (hpair : ∀ i j, i < j → a i j ≠ 0 ∧ (e : ℤ) ≤ padicValRat p (a i j))
    (hdet : d = (Q : ℚ) ^ n *
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j), (a i j) ^ 2) :
    (n * (n - 1) * e : ℕ) ≤ padicValRat p d := by
  let : Fact p.Prime := ⟨hp⟩
  have hQrat : (Q : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hQ
  have hinner (i : Fin n) :
      (∏ j ∈ Finset.univ.filter (fun j => i < j), (a i j) ^ 2) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact pow_ne_zero _ (hpair i j (Finset.mem_filter.mp hj).2).1
  have hprod :
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j), (a i j) ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hinner i)
  have hscale : padicValRat p ((Q : ℚ) ^ n) = 0 := by
    simp [padicValNat.eq_zero_of_not_dvd hpQ]
  rw [hdet, padicValRat.mul (pow_ne_zero _ hQrat) hprod, hscale, zero_add,
    padicValRat_prod Finset.univ _ (fun i _ => hinner i)]
  calc
    ((n * (n - 1) * e : ℕ) : ℤ) =
        ∑ i : Fin n, ∑ _j ∈ Finset.univ.filter (fun j => i < j), 2 * (e : ℤ) := by
      simp only [← Finset.sum_mul, sum_two_strict_pairs, Nat.cast_mul]
    _ ≤ ∑ i : Fin n, padicValRat p
        (∏ j ∈ Finset.univ.filter (fun j => i < j), (a i j) ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [padicValRat_prod (Finset.univ.filter (fun j => i < j))
        (fun j => (a i j) ^ 2)
        (fun j hj => pow_ne_zero _ (hpair i j (Finset.mem_filter.mp hj).2).1)]
      apply Finset.sum_le_sum
      intro j hj
      rw [padicValRat.pow]
      exact mul_le_mul_of_nonneg_left (hpair i j (Finset.mem_filter.mp hj).2).2
        (by norm_num)

/-- The product hypotheses already give the stronger bound with right-hand side `Q`. -/
lemma prime_power_le_scale_filtered {n p e Q : ℕ}
    {a : Fin n → Fin n → ℚ} {d : ℚ}
    (hn : 2 ≤ n) (hp : p.Prime) (hQ : 0 < Q)
    (hd_int : d.den = 1) (hd_pos : 0 < d) (hd_le : d ≤ (Q : ℚ) ^ n)
    (hpair : ∀ i j, i < j → a i j ≠ 0 ∧ (e : ℤ) ≤ padicValRat p (a i j))
    (hpQ : ¬p ∣ Q)
    (hdet : d = (Q : ℚ) ^ n *
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j), (a i j) ^ 2) :
    (p ^ e) ^ (n - 1) ≤ Q := by
  have hval := valuation_lower_bound_filtered hp hQ hpQ hpair hdet
  have hpow := (prime_power_le_rat hp hd_int hd_pos hval).trans hd_le
  have hnat : p ^ (n * (n - 1) * e) ≤ Q ^ n := by exact_mod_cast hpow
  apply (Nat.pow_le_pow_iff_left (show n ≠ 0 by omega)).mp
  calc
    ((p ^ e) ^ (n - 1)) ^ n = p ^ (n * (n - 1) * e) := by
      simp only [← pow_mul]
      congr 1
      ring
    _ ≤ Q ^ n := hnat

/-- Tail bound for a filtered double product, with integrality expressed as `d.den = 1`. -/
theorem tail_bound_filtered {n p e Q H r : ℕ}
    {a : Fin n → Fin n → ℚ} {d : ℚ}
    (hn : 2 ≤ n) (hp : p.Prime) (hQ : 0 < Q)
    (hd_int : d.den = 1) (hd_pos : 0 < d) (hd_le : d ≤ (Q : ℚ) ^ n)
    (hQH : Q ≤ H ^ (r - 1))
    (hpair : ∀ i j, i < j → a i j ≠ 0 ∧ (e : ℤ) ≤ padicValRat p (a i j))
    (hpQ : ¬p ∣ Q)
    (hdet : d = (Q : ℚ) ^ n *
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j), (a i j) ^ 2) :
    (p ^ e) ^ (n - 1) ≤ H ^ (r - 1) := by
  exact (prime_power_le_scale_filtered hn hp hQ hd_int hd_pos hd_le hpair hpQ hdet).trans hQH

/-- Tail bound for a double product written using `if i < j`. -/
theorem tail_bound {n p e Q H r : ℕ}
    {a : Fin n → Fin n → ℚ} {d : ℚ}
    (hn : 2 ≤ n) (hp : p.Prime) (hQ : 0 < Q)
    (hd_int : d.den = 1) (hd_pos : 0 < d) (hd_le : d ≤ (Q : ℚ) ^ n)
    (hQH : Q ≤ H ^ (r - 1))
    (hpair : ∀ i j, i < j → a i j ≠ 0 ∧ (e : ℤ) ≤ padicValRat p (a i j))
    (hpQ : ¬p ∣ Q)
    (hdet : d = (Q : ℚ) ^ n *
      ∏ i : Fin n, ∏ j : Fin n, if i < j then (a i j) ^ 2 else 1) :
    (p ^ e) ^ (n - 1) ≤ H ^ (r - 1) := by
  apply tail_bound_filtered hn hp hQ hd_int hd_pos hd_le hQH hpair hpQ
  simpa only [Finset.prod_filter] using hdet

/-- Filtered-product tail bound with an explicit integer witness for integrality. -/
theorem tail_bound_filtered_of_int {n p e Q H r : ℕ}
    {a : Fin n → Fin n → ℚ} {d : ℚ}
    (hn : 2 ≤ n) (hp : p.Prime) (hQ : 0 < Q)
    (hd_int : ∃ z : ℤ, d = (z : ℚ)) (hd_pos : 0 < d) (hd_le : d ≤ (Q : ℚ) ^ n)
    (hQH : Q ≤ H ^ (r - 1))
    (hpair : ∀ i j, i < j → a i j ≠ 0 ∧ (e : ℤ) ≤ padicValRat p (a i j))
    (hpQ : ¬p ∣ Q)
    (hdet : d = (Q : ℚ) ^ n *
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j), (a i j) ^ 2) :
    (p ^ e) ^ (n - 1) ≤ H ^ (r - 1) := by
  have hden : d.den = 1 := by
    obtain ⟨z, hz⟩ := hd_int
    rw [hz]
    exact Rat.den_intCast z
  exact tail_bound_filtered hn hp hQ hden hd_pos hd_le hQH hpair hpQ hdet

/-- If-product tail bound with an explicit integer witness for integrality. -/
theorem tail_bound_of_int {n p e Q H r : ℕ}
    {a : Fin n → Fin n → ℚ} {d : ℚ}
    (hn : 2 ≤ n) (hp : p.Prime) (hQ : 0 < Q)
    (hd_int : ∃ z : ℤ, d = (z : ℚ)) (hd_pos : 0 < d) (hd_le : d ≤ (Q : ℚ) ^ n)
    (hQH : Q ≤ H ^ (r - 1))
    (hpair : ∀ i j, i < j → a i j ≠ 0 ∧ (e : ℤ) ≤ padicValRat p (a i j))
    (hpQ : ¬p ∣ Q)
    (hdet : d = (Q : ℚ) ^ n *
      ∏ i : Fin n, ∏ j : Fin n, if i < j then (a i j) ^ 2 else 1) :
    (p ^ e) ^ (n - 1) ≤ H ^ (r - 1) := by
  apply tail_bound_filtered_of_int hn hp hQ hd_int hd_pos hd_le hQH hpair hpQ
  simpa only [Finset.prod_filter] using hdet

end Erdos126TailVal
