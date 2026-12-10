import Submission.PowerCores

/-!
# A factorial bound for the product of power-core coefficients

These are necessary finite coefficient-product conditions for positive primitive
arithmetic progressions whose product is a power. They do not give a contradiction
and do not settle the Erdős 672 conjecture.

`Nat.floorRoot` and `Nat.ceilRoot` are roots in the divisibility order: they
round each prime valuation down or up after division by the exponent. They are
not rounded numerical roots.

Only dependencies of the correction bound are adapted from AP672Arithmetic.lean;
the existing PowerCores gcd and coefficient-decomposition helpers are reused.
-/

set_option autoImplicit false

open scoped BigOperators

namespace AP672Arithmetic

lemma common_dvd_dist {n d i j m : ℕ} (h : n.Coprime d)
    (hi : m ∣ n + i * d) (hj : m ∣ n + j * d) : m ∣ i.dist j := by
  rcases le_total i j with hij | hji
  · rw [Nat.dist_eq_sub_of_le hij]
    exact (Nat.dvd_gcd hi hj).trans (Erdos672.powercore_ap_gcd_dvd_difference h)
  · rw [Nat.dist_eq_sub_of_le_right hji]
    exact (Nat.dvd_gcd hj hi).trans (Erdos672.powercore_ap_gcd_dvd_difference h)

lemma total_factorization_eq {n d k q r : ℕ} (hn : 0 < n)
    (hpow : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ r) (p : ℕ) :
    (∑ i ∈ Finset.range k, (n + i * d).factorization p) = r * q.factorization p := by
  have hz : ∀ i ∈ Finset.range k, n + i * d ≠ 0 := by
    intro i _
    omega
  rw [← Nat.factorization_prod_apply hz, hpow, Nat.factorization_pow]
  simp

lemma prod_dist_endpoint (m : ℕ) :
    (∏ i ∈ Finset.range m, i.dist m) = m.factorial := by
  calc
    (∏ i ∈ Finset.range m, i.dist m) =
        ∏ i ∈ Finset.range m, (m - 1 - i + 1) := by
      apply Finset.prod_congr rfl
      intro i hi
      have him := Finset.mem_range.mp hi
      rw [Nat.dist_eq_sub_of_le (by omega)]
      omega
    _ = ∏ i ∈ Finset.range m, (i + 1) := Finset.prod_range_reflect _ _
    _ = m.factorial := Finset.prod_range_add_one_eq_factorial _

lemma prod_dist_erase (k m : ℕ) (hm : m ≤ k) :
    (∏ i ∈ (Finset.range (k + 1)).erase m, i.dist m) =
      m.factorial * (k - m).factorial := by
  induction k generalizing m with
  | zero =>
    have hm0 : m = 0 := by omega
    subst m
    simp
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst m
      rw [Finset.range_add_one, Finset.erase_insert (by simp)]
      rw [prod_dist_endpoint]
      simp
    · have hm' : m ≤ k := by omega
      rw [Finset.range_add_one,
        Finset.erase_insert_of_ne (by omega : k + 1 ≠ m),
        Finset.prod_insert (by simp), ih m hm',
        Nat.dist_eq_sub_of_le_right (by omega)]
      have hsub : k + 1 - m = (k - m) + 1 := by omega
      rw [hsub, Nat.factorial_succ]
      ring

lemma max_owner_factorization_le_dist {n d i j p : ℕ} (hn : 0 < n)
    (hcop : n.Coprime d) (hp : p.Prime) (hij : i ≠ j)
    (hmax : (n + i * d).factorization p ≤ (n + j * d).factorization p) :
    (n + i * d).factorization p ≤ (i.dist j).factorization p := by
  have hi0 : n + i * d ≠ 0 := by omega
  have hj0 : n + j * d ≠ 0 := by omega
  apply (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (Nat.dist_pos_of_ne hij))).mp
  apply common_dvd_dist hcop
  · exact (hp.pow_dvd_iff_le_factorization hi0).mpr le_rfl
  · exact (hp.pow_dvd_iff_le_factorization hj0).mpr hmax

lemma owner_deleted_valuation_le_factorial {n d k m p : ℕ}
    (hn : 0 < n) (hcop : n.Coprime d) (hp : p.Prime) (hm : m ≤ k)
    (hmax : ∀ i ∈ Finset.range (k + 1),
      (n + i * d).factorization p ≤ (n + m * d).factorization p) :
    (∑ i ∈ (Finset.range (k + 1)).erase m, (n + i * d).factorization p) ≤
      k.factorial.factorization p := by
  calc
    _ ≤ ∑ i ∈ (Finset.range (k + 1)).erase m, (i.dist m).factorization p := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨him, hik⟩ := Finset.mem_erase.mp hi
      exact max_owner_factorization_le_dist hn hcop hp him (hmax i hik)
    _ = (m.factorial * (k - m).factorial).factorization p := by
      rw [← Nat.factorization_prod_apply, prod_dist_erase k m hm]
      intro i hi
      exact Nat.ne_of_gt (Nat.dist_pos_of_ne (Finset.mem_erase.mp hi).1)
    _ ≤ k.factorial.factorization p := by
      exact ((Nat.factorization_le_iff_dvd
        (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _)).mpr
        (Nat.factorial_mul_factorial_dvd_factorial hm)) p

lemma sum_residues_div_le_ceil_deleted {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (e : ι → ℕ) {r : ℕ} (hr : 0 < r)
    (j : ι) (hj : j ∈ s) :
    (∑ i ∈ s, e i % r) / r ≤
      ((∑ i ∈ s.erase j, e i) + r - 1) / r := by
  apply Nat.div_le_div_right
  have hs := s.sum_erase_add (fun i ↦ e i % r) hj
  have hsum : (∑ i ∈ s.erase j, e i % r) ≤ ∑ i ∈ s.erase j, e i :=
    Finset.sum_le_sum fun i _ ↦ Nat.mod_le _ _
  have hmod := Nat.mod_lt (e j) hr
  omega

lemma quotient_minus_sum_quotients {ι : Type*} (s : Finset ι) (e : ι → ℕ)
    {q r : ℕ} (hr : 0 < r) (hs : (∑ i ∈ s, e i) = r * q) :
    q - (∑ i ∈ s, e i / r) = (∑ i ∈ s, e i % r) / r := by
  have hsplit : (∑ i ∈ s, e i % r) + r * (∑ i ∈ s, e i / r) = r * q := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    simpa only [Nat.mod_add_div] using hs
  have hle : (∑ i ∈ s, e i / r) ≤ q :=
    Nat.le_of_mul_le_mul_left (by omega :
      r * (∑ i ∈ s, e i / r) ≤ r * q) hr
  have heq : (∑ i ∈ s, e i % r) = r * (q - (∑ i ∈ s, e i / r)) := by
    have heq' := Nat.sub_add_cancel hle
    nlinarith
  rw [heq]
  simp [Nat.ne_of_gt hr]

lemma extracted_roots_product_dvd {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {q r : ℕ} (hr : 0 < r) (hpow : s.prod f = q ^ r) :
    (∏ i ∈ s, Nat.floorRoot r (f i)) ∣ q := by
  apply (Nat.pow_dvd_pow_iff (Nat.ne_of_gt hr)).mp
  rw [← hpow, ← Finset.prod_pow]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ Nat.floorRoot_pow_dvd

lemma correction_dvd_ceilRoot_factorial {n d k q r : ℕ}
    (hn : 0 < n) (hcop : n.Coprime d) (hr : 0 < r)
    (hpow : (∏ i ∈ Finset.range (k + 1), (n + i * d)) = q ^ r) :
    (q / (∏ i ∈ Finset.range (k + 1), Nat.floorRoot r (n + i * d))) ∣
      Nat.ceilRoot r k.factorial := by
  have hterm : ∀ i ∈ Finset.range (k + 1), n + i * d ≠ 0 := by
    intro i hi
    omega
  have hroots : ∀ i ∈ Finset.range (k + 1), Nat.floorRoot r (n + i * d) ≠ 0 := by
    intro i hi
    exact Nat.floorRoot_ne_zero.mpr ⟨Nat.ne_of_gt hr, hterm i hi⟩
  have hx := extracted_roots_product_dvd (Finset.range (k + 1))
    (fun i ↦ n + i * d) hr hpow
  have hq : q ≠ 0 := by
    intro hq0
    have hp0 := Finset.prod_ne_zero_iff.mpr hterm
    rw [hpow, hq0, zero_pow (Nat.ne_of_gt hr)] at hp0
    exact hp0 rfl
  have hcorr : q / (∏ i ∈ Finset.range (k + 1), Nat.floorRoot r (n + i * d)) ≠ 0 := by
    intro hzero
    have heq := Nat.div_mul_cancel hx
    rw [hzero, zero_mul] at heq
    exact hq heq.symm
  apply (Nat.factorization_le_iff_dvd hcorr
    (Nat.ceilRoot_ne_zero.mpr ⟨Nat.ne_of_gt hr, Nat.factorial_ne_zero _⟩)).mp
  intro p
  by_cases hp : p.Prime
  · have hfac : (∏ i ∈ Finset.range (k + 1), Nat.floorRoot r (n + i * d)).factorization p =
        ∑ i ∈ Finset.range (k + 1), (n + i * d).factorization p / r := by
      rw [Nat.factorization_prod_apply hroots]
      simp [Nat.factorization_floorRoot, Finsupp.floorDiv_def]
    rw [Nat.factorization_div hx, Finsupp.coe_tsub, Pi.sub_apply, hfac]
    rw [quotient_minus_sum_quotients _ _ hr (total_factorization_eq hn hpow p)]
    obtain ⟨m, hm, hmax⟩ := (Finset.range (k + 1)).exists_max_image
      (fun i ↦ (n + i * d).factorization p) (by simp)
    have hval := owner_deleted_valuation_le_factorial hn hcop hp
      (Nat.le_of_lt_succ (Finset.mem_range.mp hm)) hmax
    have hbound := sum_residues_div_le_ceil_deleted (Finset.range (k + 1))
      (fun i ↦ (n + i * d).factorization p) hr m hm
    rw [Nat.factorization_ceilRoot]
    simp only [Finsupp.ceilDiv_def, Finsupp.mapRange_apply, Nat.ceilDiv_eq_add_pred_div]
    exact hbound.trans (Nat.div_le_div_right (by omega))
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end AP672Arithmetic

namespace Erdos672

/-- A sharp finite necessary condition on the whole coefficient product.
The witness is a natural number dividing the divisibility ceiling root of
`(k - 1)!`; this is not an impossibility result. The empty product is covered
separately by the witness `R = 1`. -/
theorem powercore_product_factorial_bound {n d k q l : ℕ}
    (hn : 0 < n) (hc : n.Coprime d) (hl : 0 < l)
    (hprod : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l) :
    ∃ R : ℕ, R ∣ Nat.ceilRoot l ((k - 1).factorial) ∧
      (∏ i ∈ Finset.range k, powercore_coeff l (n + i * d)) = R ^ l := by
  cases k with
  | zero => exact ⟨1, one_dvd _, by simp⟩
  | succ k =>
    let B := ∏ i ∈ Finset.range (k + 1), Nat.floorRoot l (n + i * d)
    have hB : 0 < B := Finset.prod_pos fun i _ =>
      (powercore_decomposition hl (Nat.add_pos_left hn (i * d))).2.1
    have hdvd : B ∣ q := AP672Arithmetic.extracted_roots_product_dvd
      (Finset.range (k + 1)) (fun i ↦ n + i * d) hl hprod
    refine ⟨q / B, ?_, ?_⟩
    · simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel, B] using
        (AP672Arithmetic.correction_dvd_ceilRoot_factorial hn hc hl hprod)
    · apply Nat.eq_of_mul_eq_mul_right (pow_pos hB l)
      calc
        (∏ i ∈ Finset.range (k + 1), powercore_coeff l (n + i * d)) * B ^ l =
            ∏ i ∈ Finset.range (k + 1), (n + i * d) := by
          dsimp only [B]
          rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro i _
          exact (powercore_decomposition hl (Nat.add_pos_left hn (i * d))).2.2.symm
        _ = q ^ l := hprod
        _ = (q / B) ^ l * B ^ l := by
          rw [← mul_pow, Nat.div_mul_cancel hdvd]

/-- For an even power on at least four positive progression terms, the
factorial-bounded correction must be nontrivial. The remaining divisors
are not ruled out by this statement. -/
theorem powercore_product_factorial_bound_of_even {n d k q l : ℕ}
    (hk : 4 ≤ k) (hn : 0 < n) (hd : 0 < d) (hc : n.Coprime d)
    (hl : 0 < l) (he : Even l)
    (hprod : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l) :
    ∃ R : ℕ, 1 < R ∧ R ∣ Nat.ceilRoot l ((k - 1).factorial) ∧
      (∏ i ∈ Finset.range k, powercore_coeff l (n + i * d)) = R ^ l := by
  obtain ⟨R, hdiv, hR⟩ := powercore_product_factorial_bound hn hc hl hprod
  have hzero : R ≠ 0 := by
    intro hz
    rw [hz, zero_dvd_iff] at hdiv
    exact (Nat.ceilRoot_ne_zero.mpr ⟨hl.ne', Nat.factorial_ne_zero _⟩) hdiv
  have hone : R ≠ 1 := by
    intro ho
    apply powercore_product_ne_one_of_even hk hn hd hl he
    simpa only [ho, one_pow] using hR
  exact ⟨R, by omega, hdiv, hR⟩

end Erdos672
