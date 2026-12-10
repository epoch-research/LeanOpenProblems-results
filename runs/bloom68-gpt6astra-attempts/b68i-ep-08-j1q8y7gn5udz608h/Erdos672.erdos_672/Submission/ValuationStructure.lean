import Mathlib

/-!
# Valuations in a finite arithmetic progression

This file is independent of the unresolved Erdos 672 conjecture.  For a prime
not dividing the step, deleting an index of maximal valuation leaves exactly
the valuations of the distances from that index.

The main valuation identity needs only `0 < n` and `¬ p ∣ d`; the coprimality
assumption `Nat.Coprime n d` is needed only for the final divisibility result.
-/

set_option autoImplicit false

namespace Erdos672Valuation

open Finset

/-- Product of the first `k` terms of the progression. -/
def apProd (n d k : ℕ) : ℕ := ∏ i ∈ range k, (n + i * d)

/-- Least common multiple of the first `k` terms of the progression. -/
def apLCM (n d k : ℕ) : ℕ := (range k).lcm fun i => n + i * d

theorem term_pos {n d : ℕ} (hn : 0 < n) (i : ℕ) : 0 < n + i * d := by
  omega

/-- A common divisor of two natural numbers divides their distance. -/
theorem dvd_dist_of_dvd {q a b : ℕ} (ha : q ∣ a) (hb : q ∣ b) :
    q ∣ Nat.dist a b := by
  exact dvd_add (Nat.dvd_sub ha hb) (Nat.dvd_sub hb ha)

/-- Divisibility transfers across a distance divisible by the same modulus. -/
theorem dvd_of_dvd_dist {q a b : ℕ} (hb : q ∣ b) (hab : q ∣ Nat.dist a b) :
    q ∣ a := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h] at hab
    exact Nat.modEq_zero_iff_dvd.mp ((Nat.modEq_of_dvd' h hab).trans hb.modEq_zero_nat)
  · rw [Nat.dist_eq_sub_of_le_right h] at hab
    exact Nat.modEq_zero_iff_dvd.mp ((Nat.modEq_of_dvd' h hab).symm.trans hb.modEq_zero_nat)

/-- A progression with step coprime to `q` hits zero modulo `q`
among its first `q` terms. -/
theorem exists_index_dvd_of_coprime {n d q : ℕ} (hq : 0 < q)
    (hdq : Nat.Coprime d q) : ∃ i < q, q ∣ n + i * d := by
  let : NeZero q := ⟨hq.ne'⟩
  let a : ZMod q := -(n : ZMod q) * (d : ZMod q)⁻¹
  refine ⟨a.val, a.val_lt, ?_⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  change (n : ZMod q) + (-(n : ZMod q) * (d : ZMod q)⁻¹) * (d : ZMod q) = 0
  rw [mul_assoc, mul_comm ((d : ZMod q)⁻¹), ZMod.coe_mul_inv_eq_one d hdq, mul_one]
  exact add_neg_cancel _

/-- The residue-hitting lemma specialized to a prime power. -/
theorem exists_index_prime_pow_dvd {n d p r : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) :
    ∃ i < p ^ r, p ^ r ∣ n + i * d :=
  exists_index_dvd_of_coprime (pow_pos hp.pos _) (hp.coprime_pow_of_not_dvd hpd)

/-- Any prime power no larger than the interval length has exponent at most
the valuation of a maximal term. -/
theorem prime_pow_le_length_le_max {n d k p m r : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hpd : ¬ p ∣ d)
    (hmax : ∀ i < k, (n + i * d).factorization p ≤ (n + m * d).factorization p)
    (hr : p ^ r ≤ k) : r ≤ (n + m * d).factorization p := by
  obtain ⟨i, hi, hdiv⟩ := exists_index_prime_pow_dvd (n := n) (r := r) hp hpd
  exact ((hp.pow_dvd_iff_le_factorization (term_pos hn i).ne').mp hdiv).trans
    (hmax i (hi.trans_le hr))

/-- A convenient, logarithm-free bound on the interval length. -/
theorem length_lt_pow_succ_max {n d k p m : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hpd : ¬ p ∣ d)
    (hmax : ∀ i < k, (n + i * d).factorization p ≤ (n + m * d).factorization p) :
    k < p ^ ((n + m * d).factorization p + 1) := by
  by_contra h
  have := prime_pow_le_length_le_max hn hp hpd hmax (Nat.le_of_not_gt h)
  omega

/-- Every positive integer smaller than the interval length has valuation
at most the maximal term valuation. -/
theorem factorization_lt_length_le_max {n d k p m a : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hpd : ¬ p ∣ d)
    (hmax : ∀ i < k, (n + i * d).factorization p ≤ (n + m * d).factorization p)
    (ha : 0 < a) (hak : a < k) : a.factorization p ≤ (n + m * d).factorization p := by
  apply prime_pow_le_length_le_max hn hp hpd hmax
  exact (Nat.le_of_dvd ha (Nat.ordProj_dvd a p)).trans hak.le

/-- The one-sided valuation inequality uses only the comparison of two term
valuations, not the fact that all intermediate indices are present. -/
theorem factorization_le_dist_of_le {n d p i m : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hpd : ¬ p ∣ d) (him : i ≠ m)
    (hval : (n + i * d).factorization p ≤ (n + m * d).factorization p) :
    (n + i * d).factorization p ≤ (Nat.dist i m).factorization p := by
  have hi : p ^ (n + i * d).factorization p ∣ n + i * d := Nat.ordProj_dvd _ _
  have hm : p ^ (n + i * d).factorization p ∣ n + m * d :=
    (hp.pow_dvd_iff_le_factorization (term_pos hn m).ne').mpr hval
  have hgap := dvd_dist_of_dvd hi hm
  rw [Nat.dist_add_add_left, Nat.dist_mul_right] at hgap
  have hcop : Nat.Coprime (p ^ (n + i * d).factorization p) d :=
    (hp.coprime_pow_of_not_dvd hpd).symm
  exact (hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne him).ne').mp
    (hcop.dvd_of_dvd_mul_right hgap)

/-- **Maximal-term valuation identity.**  In a full interval, the valuation
of every other term is exactly the valuation of its index-distance from an
index of maximal valuation.  No coprimality assumption on `n` and `d` is needed. -/
theorem factorization_eq_dist_of_max {n d k p m i : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hpd : ¬ p ∣ d) (hm : m < k)
    (hmax : ∀ j < k, (n + j * d).factorization p ≤ (n + m * d).factorization p)
    (hi : i < k) (him : i ≠ m) :
    (n + i * d).factorization p = (Nat.dist i m).factorization p := by
  apply le_antisymm (factorization_le_dist_of_le hn hp hpd him (hmax i hi))
  have hdist : Nat.dist i m < k := by
    unfold Nat.dist
    omega
  have hle := factorization_lt_length_le_max hn hp hpd hmax
    (Nat.dist_pos_of_ne him) hdist
  have hmdiv : p ^ (Nat.dist i m).factorization p ∣ n + m * d :=
    (hp.pow_dvd_iff_le_factorization (term_pos hn m).ne').mpr hle
  have hgap : p ^ (Nat.dist i m).factorization p ∣
      Nat.dist (n + i * d) (n + m * d) := by
    rw [Nat.dist_add_add_left, Nat.dist_mul_right]
    exact dvd_mul_of_dvd_left (Nat.ordProj_dvd _ _) _
  exact (hp.pow_dvd_iff_le_factorization (term_pos hn i).ne').mp
    (dvd_of_dvd_dist hmdiv hgap)

/-- Product of all nonzero index-distances from `m` in `range k`. -/
theorem prod_dist_erase {k m : ℕ} (hm : m < k) :
    (∏ i ∈ (range k).erase m, Nat.dist i m) = m.factorial * (k - 1 - m).factorial := by
  have hsplit : (range k).erase m = range m ∪ Ico (m + 1) k := by
    ext i
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hdisj : Disjoint (range m) (Ico (m + 1) k) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [mem_range, mem_Ico] at hi hj
    omega
  rw [hsplit, Finset.prod_union hdisj]
  congr 1
  · calc
      (∏ i ∈ range m, Nat.dist i m) = ∏ i ∈ range m, (m - i) := by
        apply Finset.prod_congr rfl
        intro i hi
        exact Nat.dist_eq_sub_of_le (mem_range.mp hi).le
      _ = m.factorial := by
        rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
  · rw [Finset.prod_Ico_eq_prod_range]
    have hsub : k - (m + 1) = k - 1 - m := by omega
    rw [hsub]
    calc
      (∏ i ∈ range (k - 1 - m), Nat.dist (m + 1 + i) m) =
          ∏ i ∈ range (k - 1 - m), (i + 1) := by
        apply Finset.prod_congr rfl
        intro i _
        unfold Nat.dist
        omega
      _ = (k - 1 - m).factorial := Finset.prod_range_add_one_eq_factorial _

/-- Sum of the valuations of the nonzero index-distances. -/
theorem sum_factorization_dist_erase {k m p : ℕ} (hm : m < k) :
    (∑ i ∈ (range k).erase m, (Nat.dist i m).factorization p) =
      (m.factorial * (k - 1 - m).factorial).factorization p := by
  rw [← Nat.factorization_prod_apply
    (fun i hi => (Nat.dist_pos_of_ne (mem_erase.mp hi).1).ne'), prod_dist_erase hm]

/-- The sum of all term valuations is the maximal valuation plus the
valuation of `m! * (k - 1 - m)!`. -/
theorem sum_factorization_eq_max_add_factorial {n d k p m : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hpd : ¬ p ∣ d) (hm : m < k)
    (hmax : ∀ i < k, (n + i * d).factorization p ≤ (n + m * d).factorization p) :
    (∑ i ∈ range k, (n + i * d).factorization p) =
      (n + m * d).factorization p +
        (m.factorial * (k - 1 - m).factorial).factorization p := by
  rw [← Finset.add_sum_erase (range k) _ (mem_range.mpr hm)]
  congr 1
  calc
    (∑ i ∈ (range k).erase m, (n + i * d).factorization p) =
        ∑ i ∈ (range k).erase m, (Nat.dist i m).factorization p := by
      apply Finset.sum_congr rfl
      intro i hi
      exact factorization_eq_dist_of_max hn hp hpd hm hmax
        (mem_range.mp (mem_erase.mp hi).2) (mem_erase.mp hi).1
    _ = (m.factorial * (k - 1 - m).factorial).factorization p :=
      sum_factorization_dist_erase hm

/-- Product version of the valuation-sum formula. -/
theorem factorization_apProd_eq_max_add_factorial {n d k p m : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hpd : ¬ p ∣ d) (hm : m < k)
    (hmax : ∀ i < k, (n + i * d).factorization p ≤ (n + m * d).factorization p) :
    (apProd n d k).factorization p = (n + m * d).factorization p +
      (m.factorial * (k - 1 - m).factorial).factorization p := by
  rw [apProd, Nat.factorization_prod_apply (fun i _ => (term_pos hn i).ne')]
  exact sum_factorization_eq_max_add_factorial hn hp hpd hm hmax

/-- Existence of an index of maximal valuation in a nonempty interval. -/
theorem exists_max_factorization {n d k p : ℕ} (hk : 1 ≤ k) :
    ∃ m < k, ∀ i < k, (n + i * d).factorization p ≤ (n + m * d).factorization p := by
  obtain ⟨m, hm, hmax⟩ := (range k).exists_max_image
    (fun i => (n + i * d).factorization p) ⟨0, mem_range.mpr (by omega)⟩
  exact ⟨m, mem_range.mp hm, fun i hi => hmax i (mem_range.mpr hi)⟩

theorem apProd_pos {n d k : ℕ} (hn : 0 < n) : 0 < apProd n d k :=
  Finset.prod_pos (fun i _ => term_pos hn i)

theorem apLCM_pos {n d k : ℕ} (hn : 0 < n) : 0 < apLCM n d k := by
  apply Nat.pos_of_ne_zero
  exact Finset.lcm_ne_zero_iff.mpr (fun i _ => (term_pos hn i).ne')

theorem apLCM_dvd_apProd (n d k : ℕ) : apLCM n d k ∣ apProd n d k :=
  (range k).lcm_dvd_prod (fun i => n + i * d)

/-- The LCM has the maximal term valuation. -/
theorem factorization_apLCM_eq_max {n d k p m : ℕ} (hn : 0 < n) (hm : m < k)
    (hmax : ∀ i < k, (n + i * d).factorization p ≤ (n + m * d).factorization p) :
    (apLCM n d k).factorization p = (n + m * d).factorization p := by
  rw [apLCM, Finset.factorization_lcm (fun i _ => (term_pos hn i).ne')]
  exact le_antisymm (Finset.sup_le (fun i hi => hmax i (mem_range.mp hi)))
    (Finset.le_sup (f := fun i => (n + i * d).factorization p) (mem_range.mpr hm))

/-- Exact prime valuation of the product divided by the LCM. -/
theorem factorization_apProd_div_apLCM {n d k p m : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hpd : ¬ p ∣ d) (hm : m < k)
    (hmax : ∀ i < k, (n + i * d).factorization p ≤ (n + m * d).factorization p) :
    (apProd n d k / apLCM n d k).factorization p =
      (m.factorial * (k - 1 - m).factorial).factorization p := by
  rw [Nat.factorization_div (apLCM_dvd_apProd n d k), Finsupp.tsub_apply,
    factorization_apProd_eq_max_add_factorial hn hp hpd hm hmax,
    factorization_apLCM_eq_max hn hm hmax, Nat.add_sub_cancel_left]

theorem term_coprime_step {n d : ℕ} (hnd : Nat.Coprime n d) (i : ℕ) :
    Nat.Coprime (n + i * d) d :=
  (Nat.coprime_add_mul_right_left n d i).mpr hnd

/-- A prime dividing the step divides none of the terms of a primitive
arithmetic progression. -/
theorem factorization_term_eq_zero_of_dvd_step {n d p : ℕ} (hnd : Nat.Coprime n d)
    (hp : p.Prime) (hpd : p ∣ d) (i : ℕ) : (n + i * d).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hpi
  have hdiv := Nat.dvd_gcd hpi hpd
  rw [(term_coprime_step hnd i).gcd_eq_one] at hdiv
  exact hp.not_dvd_one hdiv

/-- For a primitive positive arithmetic progression, the product divided
by the LCM divides `(k - 1)!`.  There is no perfect-power hypothesis. -/
theorem apProd_div_apLCM_dvd_factorial {n d k : ℕ} (hn : 0 < n)
    (hnd : Nat.Coprime n d) (hk : 1 ≤ k) :
    apProd n d k / apLCM n d k ∣ (k - 1).factorial := by
  have hquot : apProd n d k / apLCM n d k ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (apProd_pos hn) (apLCM_dvd_apProd n d k))
      (apLCM_pos hn)).ne'
  apply (Nat.factorization_prime_le_iff_dvd hquot (Nat.factorial_ne_zero _)).mp
  intro p hp
  by_cases hpd : p ∣ d
  · have hP : (apProd n d k).factorization p = 0 := by
      rw [apProd, Nat.factorization_prod_apply (fun i _ => (term_pos hn i).ne')]
      exact Finset.sum_eq_zero (fun i _ => factorization_term_eq_zero_of_dvd_step hnd hp hpd i)
    rw [Nat.factorization_div (apLCM_dvd_apProd n d k), Finsupp.tsub_apply, hP,
      Nat.zero_sub]
    exact Nat.zero_le _
  · obtain ⟨m, hm, hmax⟩ := exists_max_factorization (n := n) (d := d) (p := p) hk
    rw [factorization_apProd_div_apLCM hn hp hpd hm hmax]
    exact (Nat.factorization_le_iff_dvd
      (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _)).mpr
        (Nat.factorial_mul_factorial_dvd_factorial (by omega : m ≤ k - 1)) p

/-- An equivalent division-free form of the factorial divisibility bound. -/
theorem apProd_dvd_apLCM_mul_factorial {n d k : ℕ} (hn : 0 < n)
    (hnd : Nat.Coprime n d) (hk : 1 ≤ k) :
    apProd n d k ∣ apLCM n d k * (k - 1).factorial := by
  calc
    apProd n d k = (apProd n d k / apLCM n d k) * apLCM n d k :=
      (Nat.div_mul_cancel (apLCM_dvd_apProd n d k)).symm
    _ ∣ (k - 1).factorial * apLCM n d k :=
      mul_dvd_mul (apProd_div_apLCM_dvd_factorial hn hnd hk) dvd_rfl
    _ = apLCM n d k * (k - 1).factorial := Nat.mul_comm _ _

/-! ## Axiom audit

Every declaration below is kernel-checked.  The only permitted logical axioms
are `propext`, `Classical.choice`, and `Quot.sound`.
-/


end Erdos672Valuation
