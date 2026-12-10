import Submission.FactorialOverlap

/-!
# Exact prime-valuation profiles of a primitive arithmetic progression

The full interval of indices supplies a root modulo every prime power no larger than
its length. Thus, away from a maximal-valuation pivot, the prime valuation equals the
valuation of the index gap. No classification of simultaneous profiles is assumed.
-/

namespace Erdos672.Reduction

open Finset

/-- A full reduced residue progression contains a term divisible by its modulus. -/
theorem exists_ap_term_dvd_modulus (n d m : ℕ) (hm : 0 < m) (hd : d.Coprime m) :
    ∃ i < m, m ∣ n + i * d := by
  let : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let a : ZMod m := -(n : ZMod m) * (d : ZMod m)⁻¹
  refine ⟨a.val, ZMod.val_lt a, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  dsimp [a]
  calc
    (n : ZMod m) + (-(n : ZMod m) * (d : ZMod m)⁻¹) * d =
        n + -(n : ZMod m) * ((d : ZMod m) * (d : ZMod m)⁻¹) := by ring
    _ = 0 := by rw [ZMod.coe_mul_inv_eq_one d hd]; ring

/-- A pivot of maximal valuation has valuation at least that of every nonzero index gap. -/
theorem factorization_dist_le_pivot {n d k r i p : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hpd : ¬ p ∣ d) (hr : r < k) (hi : i < k) (hir : i ≠ r)
    (hmax : ∀ j ∈ range k,
      (n + j * d).factorization p ≤ (n + r * d).factorization p) :
    (Nat.dist i r).factorization p ≤ (n + r * d).factorization p := by
  have hgap : 0 < Nat.dist i r := Nat.dist_pos_of_ne hir
  have hgapk : Nat.dist i r < k := by
    rcases le_total i r with h | h
    · rw [Nat.dist_eq_sub_of_le h]
      omega
    · rw [Nat.dist_eq_sub_of_le_right h]
      omega
  have hdiv : p ^ (Nat.dist i r).factorization p ∣ Nat.dist i r :=
    (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hgap)).mpr le_rfl
  have hpowk : p ^ (Nat.dist i r).factorization p < k :=
    (Nat.le_of_dvd hgap hdiv).trans_lt hgapk
  obtain ⟨j, hj, hjdiv⟩ := exists_ap_term_dvd_modulus n d
    (p ^ (Nat.dist i r).factorization p) (pow_pos hp.pos _)
    (hp.coprime_pow_of_not_dvd hpd)
  have hv : (Nat.dist i r).factorization p ≤ (n + j * d).factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mp hjdiv
  exact hv.trans (hmax j (mem_range.mpr (hj.trans hpowk)))

/-- Exact off-pivot valuations; unlike the factorial bound, this uses the full index interval. -/
theorem factorization_ap_eq_dist {n d k r i p : ℕ} (hn : 0 < n)
    (hnd : n.gcd d = 1) (hp : p.Prime) (hpd : ¬ p ∣ d)
    (hr : r < k) (hi : i < k) (hir : i ≠ r)
    (hmax : ∀ j ∈ range k,
      (n + j * d).factorization p ≤ (n + r * d).factorization p) :
    (n + i * d).factorization p = (Nat.dist i r).factorization p := by
  apply Nat.le_antisymm (factorization_ap_le_dist hn hnd hir (hmax i (mem_range.mpr hi)))
  have hgap : 0 < Nat.dist i r := Nat.dist_pos_of_ne hir
  have hdivr : p ^ (Nat.dist i r).factorization p ∣ n + r * d :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mpr
      (factorization_dist_le_pivot hn hp hpd hr hi hir hmax)
  have hdivg : p ^ (Nat.dist i r).factorization p ∣ Nat.dist i r :=
    (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hgap)).mpr le_rfl
  have hdivgd := dvd_mul_of_dvd_left hdivg d
  apply (hp.pow_dvd_iff_le_factorization (by omega)).mp
  rcases le_total i r with h | h
  · rw [Nat.dist_eq_sub_of_le h] at hdivgd hdivr ⊢
    have he : n + r * d = (n + i * d) + (r - i) * d := by
      calc
        _ = n + (i + (r - i)) * d := by rw [Nat.add_sub_of_le h]
        _ = _ := by ring
    rw [he] at hdivr
    exact (Nat.dvd_add_left hdivgd).mp hdivr
  · rw [Nat.dist_eq_sub_of_le_right h] at hdivgd hdivr ⊢
    have he : n + i * d = (n + r * d) + (i - r) * d := by
      calc
        _ = n + (r + (i - r)) * d := by rw [Nat.add_sub_of_le h]
        _ = _ := by ring
    rw [he]
    exact dvd_add hdivr hdivgd

/-- Exact valuation of the product after deleting a maximal pivot. -/
theorem sum_factorization_erase_eq_factorial {n d k r p : ℕ} (hn : 0 < n)
    (hnd : n.gcd d = 1) (hp : p.Prime) (hpd : ¬ p ∣ d) (hr : r < k)
    (hmax : ∀ j ∈ range k,
      (n + j * d).factorization p ≤ (n + r * d).factorization p) :
    (∑ i ∈ (range k).erase r, (n + i * d).factorization p) =
      (r.factorial * (k - 1 - r).factorial).factorization p := by
  have hgap : ∀ i ∈ (range k).erase r, Nat.dist i r ≠ 0 := by
    intro i hi h
    exact (mem_erase.mp hi).1 (Nat.eq_of_dist_eq_zero h)
  calc
    _ = ∑ i ∈ (range k).erase r, (Nat.dist i r).factorization p := by
      apply sum_congr rfl
      intro i hi
      exact factorization_ap_eq_dist hn hnd hp hpd hr
        (mem_range.mp (mem_erase.mp hi).2) (mem_erase.mp hi).1 hmax
    _ = (∏ i ∈ (range k).erase r, Nat.dist i r).factorization p :=
      (Nat.factorization_prod_apply hgap).symm
    _ = _ := by rw [prod_dist_erase_range hr]

/-- Exact valuation of the full product, including its maximal pivot. -/
theorem ap_prod_factorization_eq_pivot_add {n d k r p : ℕ} (hn : 0 < n)
    (hnd : n.gcd d = 1) (hp : p.Prime) (hpd : ¬ p ∣ d) (hr : r < k)
    (hmax : ∀ j ∈ range k,
      (n + j * d).factorization p ≤ (n + r * d).factorization p) :
    (∏ i ∈ range k, (n + i * d)).factorization p =
      (n + r * d).factorization p +
        (r.factorial * (k - 1 - r).factorial).factorization p := by
  rw [Nat.factorization_prod_apply (fun i _ => by omega),
    ← sum_erase_add (range k) (fun i => (n + i * d).factorization p) (mem_range.mpr hr),
    sum_factorization_erase_eq_factorial hn hnd hp hpd hr hmax]
  exact Nat.add_comm _ _

/-- A perfect-power product determines the maximal-pivot valuation modulo the exponent. -/
theorem exponent_dvd_pivot_add_factorial {n d k r p l q : ℕ} (hn : 0 < n)
    (hnd : n.gcd d = 1) (hp : p.Prime) (hpd : ¬ p ∣ d) (hr : r < k)
    (hmax : ∀ j ∈ range k,
      (n + j * d).factorization p ≤ (n + r * d).factorization p)
    (hP : (∏ i ∈ range k, (n + i * d)) = q ^ l) :
    l ∣ (n + r * d).factorization p +
      (r.factorial * (k - 1 - r).factorial).factorization p := by
  have h := ap_prod_factorization_eq_pivot_add hn hnd hp hpd hr hmax
  rw [hP, Nat.factorization_pow, Finsupp.nsmul_apply, smul_eq_mul] at h
  exact ⟨q.factorization p, h.symm⟩

/-- The pivot entry in the coefficient profile is minus the factorial valuation. -/
theorem pivot_factorization_zmod {n d k r p l q : ℕ} (hn : 0 < n)
    (hnd : n.gcd d = 1) (hp : p.Prime) (hpd : ¬ p ∣ d) (hr : r < k)
    (hmax : ∀ j ∈ range k,
      (n + j * d).factorization p ≤ (n + r * d).factorization p)
    (hP : (∏ i ∈ range k, (n + i * d)) = q ^ l) :
    ((n + r * d).factorization p : ZMod l) =
      -((r.factorial * (k - 1 - r).factorial).factorization p : ZMod l) := by
  apply eq_neg_iff_add_eq_zero.mpr
  rw [← Nat.cast_add]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr
    (exponent_dvd_pivot_add_factorial hn hnd hp hpd hr hmax hP)

/-- Primes dividing the common difference have zero valuation in every primitive AP term. -/
theorem factorization_ap_eq_zero_of_dvd_difference {n d p : ℕ}
    (hnd : n.gcd d = 1) (hp : p.Prime) (hpd : p ∣ d) (i : ℕ) :
    (n + i * d).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hpi
  have h := Nat.dvd_gcd hpi hpd
  rw [(coprime_ap_term hnd i).gcd_eq_one] at h
  exact hp.not_dvd_one h

/-- Primes at least the progression length occur to exponent divisible by `l` in each term. -/
theorem exponent_dvd_factorization_of_length_le {n d k i p l q : ℕ} (hn : 0 < n)
    (hnd : n.gcd d = 1) (hi : i < k) (hkp : k ≤ p)
    (hP : (∏ j ∈ range k, (n + j * d)) = q ^ l) :
    l ∣ (n + i * d).factorization p := by
  by_cases hp : p.Prime
  · by_cases hpd : p ∣ d
    · rw [factorization_ap_eq_zero_of_dvd_difference hnd hp hpd i]
      exact dvd_zero _
    · obtain ⟨r, hr, hmax⟩ := exists_max_image (range k)
        (fun j => (n + j * d).factorization p) ⟨i, mem_range.mpr hi⟩
      have hrk := mem_range.mp hr
      by_cases hir : i = r
      · subst i
        have h := exponent_dvd_pivot_add_factorial hn hnd hp hpd hrk hmax hP
        have hfac : (r.factorial * (k - 1 - r).factorial).factorization p = 0 := by
          rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
            Finsupp.add_apply,
            Nat.factorization_factorial_eq_zero_of_lt (by omega),
            Nat.factorization_factorial_eq_zero_of_lt (by omega)]
        simpa only [hfac, add_zero] using h
      · rw [factorization_ap_eq_dist hn hnd hp hpd hrk hi hir hmax]
        have hgap : Nat.dist i r < p := by
          rcases le_total i r with h | h
          · rw [Nat.dist_eq_sub_of_le h]
            omega
          · rw [Nat.dist_eq_sub_of_le_right h]
            omega
        rw [Nat.factorization_eq_zero_of_lt hgap]
        exact dvd_zero _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact dvd_zero _

/-- Every prime column of an actual perfect-power product is an inactive column or a
factorial-pivot column. This necessary condition does not assert simultaneous solubility. -/
theorem power_product_prime_profile {n d k p l q : ℕ} (hn : 0 < n)
    (hnd : n.gcd d = 1) (hk : 0 < k)
    (hP : (∏ i ∈ range k, (n + i * d)) = q ^ l) :
    (∀ i < k, ((n + i * d).factorization p : ZMod l) = 0) ∨
      ∃ r < k, ∀ i < k, ((n + i * d).factorization p : ZMod l) =
        if i = r then -((r.factorial * (k - 1 - r).factorial).factorization p : ZMod l)
        else ((Nat.dist i r).factorization p : ZMod l) := by
  by_cases hp : p.Prime
  · by_cases hpd : p ∣ d
    · left
      intro i _
      rw [factorization_ap_eq_zero_of_dvd_difference hnd hp hpd i, Nat.cast_zero]
    · obtain ⟨r, hr, hmax⟩ := exists_max_image (range k)
        (fun j => (n + j * d).factorization p) ⟨0, mem_range.mpr hk⟩
      refine Or.inr ⟨r, mem_range.mp hr, ?_⟩
      intro i hi
      by_cases hir : i = r
      · subst i
        simpa only [ite_true] using
          pivot_factorization_zmod hn hnd hp hpd (mem_range.mp hr) hmax hP
      · rw [if_neg hir, factorization_ap_eq_dist hn hnd hp hpd (mem_range.mp hr) hi hir hmax]
  · left
    intro i _
    rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.cast_zero]

/-- Each term of a perfect-power product is an `l`th power times an `l`th-power-free
coefficient supported on primes below the progression length. -/
theorem exists_smooth_power_factor {n d k i l q : ℕ} (hn : 0 < n)
    (hnd : n.gcd d = 1) (hi : i < k) (hl : 0 < l)
    (hP : (∏ j ∈ range k, (n + j * d)) = q ^ l) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n + i * d = a * b ^ l ∧
      (∀ p : ℕ, p.Prime → p ∣ a → p < k) ∧
      ∀ p : ℕ, a.factorization p < l := by
  let b := Nat.floorRoot l (n + i * d)
  let a := (n + i * d) / b ^ l
  have hT : n + i * d ≠ 0 := by omega
  have hb : 0 < b := Nat.pos_of_ne_zero (Nat.floorRoot_ne_zero.mpr ⟨Nat.ne_of_gt hl, hT⟩)
  have hdiv : b ^ l ∣ n + i * d := Nat.floorRoot_pow_dvd
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) (pow_pos hb _)
  have hfac (p : ℕ) : a.factorization p = (n + i * d).factorization p % l := by
    dsimp [a]
    rw [Nat.factorization_div hdiv, Finsupp.tsub_apply, Nat.factorization_pow,
      Finsupp.nsmul_apply, smul_eq_mul]
    dsimp [b]
    rw [Nat.factorization_floorRoot, Finsupp.floorDiv_apply, Nat.floorDiv_eq_div]
    exact (Nat.mod_def _ _).symm
  refine ⟨a, b, ha, hb, (Nat.div_mul_cancel hdiv).symm, ?_, ?_⟩
  · intro p hp hpa
    by_contra! hkp
    have hval := (hp.dvd_iff_one_le_factorization (Nat.ne_of_gt ha)).mp hpa
    rw [hfac p, Nat.mod_eq_zero_of_dvd
      (exponent_dvd_factorization_of_length_le hn hnd hi hkp hP)] at hval
    omega
  · intro p
    rw [hfac p]
    exact Nat.mod_lt _ hl

end Erdos672.Reduction
