import Submission.Height

/-! # The arithmetic contribution to the height estimate

Write `c=a+b`, `d=gcd(c,2a)`. Dividing out `d` leaves exactly those levels
of the prime powers dividing `c` which fail to divide `2a`. Their logarithmic
weight controls the projective height of the pair.
-/

namespace Erdos126

/-- Prime exponent expansion for the logarithm, with the prime set allowed to
contain redundant primes. -/
theorem log_eq_sum_factor (S : Finset ℕ) {n : ℕ} (hn : 0 < n) (hS : n.primeFactors ⊆ S) :
    Real.log (n : ℝ) = ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p := by
  calc
    Real.log (n : ℝ) = Real.log (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) := by
      congr 1
      exact_mod_cast Nat.prod_primeFactors_pow_factorization hn.ne'
    _ = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
      rw [Real.log_prod (fun p hp => pow_ne_zero _ <| by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
      simp [Real.log_pow]
    _ = _ := Finset.sum_subset hS (fun p _ hp => by
      have h0 : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [h0])

/-- For each prime the exponent of `n` counts the levels `p^k` which divide it. -/
theorem prime_level_sum {n N p : ℕ} (hn : 0<n) (hN : n ≤ N) (hp : p.Prime) :
    (n.factorization p : ℝ) * Real.log p =
      ∑ k ∈ Finset.Icc 1 (Nat.log p N), if p^k ∣ n then Real.log p else 0 := by
  have hexp := Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd hn
    ((hp.pow_dvd_iff_le_factorization hn.ne').mpr (le_refl (n.factorization p)))).trans hN)
  rw [← Finset.sum_filter]
  have he : {k ∈ Finset.Icc 1 (Nat.log p N) | p^k ∣ n} = Finset.Icc 1 (n.factorization p) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, hp.pow_dvd_iff_le_factorization hn.ne']
    omega
  rw [he, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

/-- Expanding the logarithm over all allowed primes and levels. -/
theorem log_eq_levels {n N : ℕ} (S : Finset ℕ) (hn : 0<n) (hN : n ≤ N)
    (hS : ∀ p ∈ S, Nat.Prime p) (hsm : n.primeFactors ⊆ S) :
    Real.log (n : ℝ) = ∑ p ∈ S, ∑ k ∈ Finset.Icc 1 (Nat.log p N),
      if p^k ∣ n then Real.log p else 0 := by
  rw [log_eq_sum_factor S hn hsm]
  exact Finset.sum_congr rfl fun p hp => prime_level_sum hn hN (hS p hp)

/-- A restricted expansion is bounded by the whole logarithm, even if some prime
factors of `n` are missing. -/
theorem levels_le_log {n N : ℕ} (S : Finset ℕ) (hn : 0<n) (hN : n ≤ N)
    (hS : ∀ p ∈ S, Nat.Prime p) :
    (∑ p ∈ S, ∑ k ∈ Finset.Icc 1 (Nat.log p N), if p^k ∣ n then Real.log p else 0) ≤
      Real.log n := by
  let U := n.primeFactors ∪ S
  have hU : ∀ p ∈ U, Nat.Prime p := fun p hp => (Finset.mem_union.mp hp).elim
    Nat.prime_of_mem_primeFactors (hS p)
  rw [log_eq_levels U hn hN hU Finset.subset_union_left]
  refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right (fun p _ _ => ?_)
  exact Finset.sum_nonneg fun k _ => by split_ifs <;> first | exact Real.log_natCast_nonneg p | rfl

/-- All levels at any one prime have combined logarithmic weight at most `log N`. -/
theorem full_level_sum_le_log {N : ℕ} (hN : N ≠ 0) {p : ℕ} (hp : p.Prime) :
    (∑ _k ∈ Finset.Icc 1 (Nat.log p N), Real.log p) ≤ Real.log N := by
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← Real.log_pow]
  exact Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) _) (by exact_mod_cast Nat.pow_log_le_self p hN)

private theorem pairHt_le_reduced_sq (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    pairHt a b ≤ ((a+b)/(a+b).gcd (2*a))^2 := by
  let g := a.gcd b
  let d := (a+b).gcd (2*a)
  let x := (a+b) / d
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hd : d ∣ 2 * g := by
    have xx : d ∣ (2*(a+b)).gcd (2*a) := Nat.dvd_gcd
      ((Nat.gcd_dvd_left ..).trans (dvd_mul_left _ _)) (Nat.gcd_dvd_right ..)
    rwa [Nat.gcd_mul_left, add_comm a b, Nat.gcd_add_self_left, Nat.gcd_comm b a] at xx
  have hdle : d ≤ 2 * g := Nat.le_of_dvd (by omega) hd
  have hmin : g ≤ min a b := le_min (Nat.le_of_dvd ha (Nat.gcd_dvd_left ..))
    (Nat.le_of_dvd hb (Nat.gcd_dvd_right ..))
  have h : pairHt a b + 1 ≤ 2 * x := by
    apply Nat.le_of_mul_le_mul_right (c := g) _ hg
    calc
      (pairHt a b + 1) * g = max a b + g := by rw [add_mul, one_mul]; congr 1; exact pairHt_mul_gcd _ _
      _ ≤ max a b + min a b := Nat.add_le_add_left hmin _
      _ = a+b := max_add_min _ _
      _ = x * d := (Nat.div_mul_cancel (Nat.gcd_dvd_left ..)).symm
      _ ≤ x * (2*g) := Nat.mul_le_mul_left _ hdle
      _ = _ := by ac_rfl
  have hsq : 2*x ≤ x^2 + 1 := by
    exact_mod_cast (show 2*(x : ℤ) ≤ (x:ℤ)^2 + 1 by nlinarith [sq_nonneg ((x : ℤ)-1)])
  change pairHt a b ≤ x^2
  omega

/-- The contribution from all active levels at one prime. -/
theorem active_level_count {a b N p : ℕ} (ha : 0<a) (hN : a+b ≤ N) (hp : p.Prime) :
    (((a+b)/(a+b).gcd (2*a)).factorization p : ℝ) * Real.log p =
    ∑ k ∈ Finset.Icc 1 (Nat.log p N), if p^k ∣ a+b ∧ ¬p^k ∣ 2*a then Real.log p else 0 := by
  let c := a+b
  let z := 2*a
  have hc : c ≠ 0 := by dsimp [c]; omega
  have hz : z ≠ 0 := by dsimp [z]; omega
  have hexp : c.factorization p ≤ Nat.log p N := Nat.le_log_of_pow_le hp.one_lt
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero hc) ((hp.pow_dvd_iff_le_factorization hc).2 le_rfl)).trans hN)
  change ((c / c.gcd z).factorization p : ℝ) * Real.log p =
    ∑ k ∈ Finset.Icc _ _, if (p^k ∣ c ∧ ¬p^k ∣ z) then Real.log p else 0
  rw [← Finset.sum_filter]
  have he : { k ∈ Finset.Icc 1 (Nat.log p N) | p^k ∣ c ∧ ¬p^k ∣ z } =
      Finset.Ioc (z.factorization p) (c.factorization p) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc,
      hp.pow_dvd_iff_le_factorization hc, hp.pow_dvd_iff_le_factorization hz]
    omega
  rw [he, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
  congr 2
  rw [Nat.factorization_div (Nat.gcd_dvd_left ..), Finsupp.tsub_apply,
    Nat.factorization_gcd hc hz, Finsupp.inf_apply]
  omega

/-- A pair-height bound by weighted prime-power levels. -/
theorem logHt_le_active (a b N : ℕ) (S : Finset ℕ) (ha : 0 < a) (hb : 0 < b)
    (hN : a+b ≤ N) (hS : ∀ p ∈ S, Nat.Prime p) (hsm : (a+b).primeFactors ⊆ S) :
    Real.log ((max a b / a.gcd b : ℕ) : ℝ) ≤
      2 * ∑ p ∈ S, ∑ k ∈ Finset.Icc 1 (Nat.log p N),
        if p^k ∣ a+b ∧ ¬p^k ∣ 2*a then Real.log p else 0 := by
  let c := a+b
  let d := c.gcd (2*a)
  let x := c/d
  have hc : 0 < c := by dsimp [c]; omega
  have hx0 : 0 < x := Nat.div_pos (Nat.le_of_dvd hc (Nat.gcd_dvd_left ..))
    (Nat.gcd_pos_of_pos_left _ hc)
  have hlog := Real.log_le_log (show (0 : ℝ) < pairHt a b by exact_mod_cast pairHt_pos ha)
    (show (pairHt a b : ℝ) ≤ (x : ℝ)^2 by exact_mod_cast pairHt_le_reduced_sq a b ha hb)
  have hxs : x.primeFactors ⊆ S := (Nat.primeFactors_mono (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)) hc.ne').trans hsm
  rw [Real.log_pow, log_eq_sum_factor S hx0 hxs] at hlog
  refine hlog.trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl fun p hp => active_level_count ha hN (hS p hp)

end Erdos126
