import FormalConjecturesUtil

/-!
# Prime-valuation weights for pair sums

The logarithm of a positive integer is the sum, over any set containing its
prime factors, of the exponents of these primes times their log.  If we
subtract the predictable contributions to `a+b` (the gcd and a factor `2`),
the remaining weight is bounded by the excess above the valuations of `2*a`.
-/

namespace Erdos126

noncomputable def wval (p m : ℕ) : ℝ := (m.factorization p : ℝ) * Real.log p

noncomputable def xcess (p a b : ℕ) : ℝ := max 0 (wval p (a+b) - wval p (2*a))

theorem wval_nonneg (p m : ℕ) : 0 ≤ wval p m :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

theorem wval_eq_zero_of_not_dvd {p m : ℕ} (h : ¬p ∣ m) : wval p m = 0 := by
  simp [wval, Nat.factorization_eq_zero_of_not_dvd h]

theorem sum_wval_eq (S : Finset ℕ) {m : ℕ} (hm : 0 < m) (hs : m.primeFactors ⊆ S) :
    ∑ p ∈ S, wval p m = Real.log m := by
  have h : ∑ p ∈ m.primeFactors, wval p m = ∑ p ∈ S, wval p m :=
    Finset.sum_subset hs fun p _ hp => by
      rw [← Nat.support_factorization] at hp
      simp [wval, Finsupp.notMem_support_iff.mp hp]
  rw [← h]
  have he : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hm.ne'
  conv_rhs => rw [he]
  rw [Real.log_prod]
  · simp [wval, Real.log_pow]
  · intro p hp
    apply pow_ne_zero
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem sum_wval_le (S : Finset ℕ) {m : ℕ} (hm : 0 < m) :
    ∑ p ∈ S, wval p m ≤ Real.log m := by
  rw [← sum_wval_eq (S ∪ m.primeFactors) hm Finset.subset_union_right]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun p _ _ => wval_nonneg p m

theorem wval_le_log (p : ℕ) {m : ℕ} (hm : 0 < m) : wval p m ≤ Real.log m := by
  simpa using sum_wval_le {p} hm

theorem wval_mul (p : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    wval p (a*b) = wval p a + wval p b := by
  simp [wval, Nat.factorization_mul ha.ne' hb.ne', add_mul]

theorem wval_gcd (p : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    wval p (Nat.gcd a b) = min (wval p a) (wval p b) := by
  unfold wval
  rw [Nat.factorization_gcd ha.ne' hb.ne', Finsupp.inf_apply]
  change ((min _ _ : ℕ) : ℝ) * _ = _
  rw [Nat.cast_min, min_mul_of_nonneg _ _ (Real.log_natCast_nonneg _)]

theorem wval_sub_wval_le {p a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    wval p a - wval p b ≤ Real.log (max a b : ℕ) - Real.log (Nat.gcd a b) := by
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hq : 0 < a / g := Nat.div_pos (Nat.gcd_le_left b ha) hg
  have hd : wval p (a / g) + wval p g = wval p a := by
    rw [← wval_mul p hq hg, Nat.div_mul_cancel hga]
  have hvb : wval p g ≤ wval p b := by
    simpa only [g, wval_gcd p ha hb] using min_le_right (wval p a) (wval p b)
  have hq' := wval_le_log p hq
  rw [Nat.cast_div hga (by positivity : (g : ℝ) ≠ 0), Real.log_div (by positivity) (by positivity)] at hq'
  have hma : Real.log a ≤ Real.log (max a b : ℕ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast le_max_left a b)
  change _ ≤ _ - Real.log g
  linarith

theorem two_mul_sum_xcess_ge (S : Finset ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hs : (a+b).primeFactors ⊆ S) :
    Real.log (max a b : ℕ) - Real.log (Nat.gcd a b) ≤ 2 * ∑ p ∈ S, xcess p a b := by
  have hab : 0 < a + b := by omega
  have hg : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b ha
  have hlocal (p : ℕ) : wval p (a+b) ≤ wval p (a.gcd b) + wval p 2 + xcess p a b := by
    have h₂ := wval_nonneg p 2
    have hx : 0 ≤ xcess p a b := le_max_left _ _
    by_cases h : wval p (a+b) ≤ wval p (a.gcd b)
    · linarith
    · have hmin : min (wval p a) (wval p (a+b)) = wval p (a.gcd b) := by
        rw [← wval_gcd p ha hab, Nat.gcd_self_add_right]
      have he : wval p a = wval p (a.gcd b) := by
        by_cases h' : wval p a ≤ wval p (a+b)
        · rwa [min_eq_left h'] at hmin
        · rw [min_eq_right (le_of_not_ge h')] at hmin
          exact False.elim (h hmin.le)
      have hle : wval p (a+b) - wval p (2*a) ≤ xcess p a b := le_max_right _ _
      rw [wval_mul p (by decide) ha, he] at hle
      linarith
  have htotal := Finset.sum_le_sum (s := S) (fun p _ => hlocal p)
  rw [sum_wval_eq S hab hs, Finset.sum_add_distrib, Finset.sum_add_distrib] at htotal
  have hg' := sum_wval_le S hg
  have h2 := sum_wval_le S (show 0 < (2 : ℕ) by decide)
  have hcast : (4 : ℝ) * (a.gcd b : ℕ) * (max a b : ℕ) ≤ ((a+b : ℕ) : ℝ)^2 := by
    push_cast
    have hag : (a.gcd b : ℝ) ≤ a := by exact_mod_cast Nat.gcd_le_left b ha
    have hbg : (a.gcd b : ℝ) ≤ b := by exact_mod_cast Nat.gcd_le_right a hb
    rcases le_total (a : ℝ) b with h | h
    · rw [max_eq_right h]
      nlinarith [mul_le_mul_of_nonneg_right hag (Nat.cast_nonneg b), sq_nonneg ((a : ℝ)-b)]
    · rw [max_eq_left h]
      nlinarith [mul_le_mul_of_nonneg_right hbg (Nat.cast_nonneg a), sq_nonneg ((a : ℝ)-b)]
  have hlog := Real.log_le_log (by positivity) hcast
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    hlog4, Real.log_pow] at hlog
  norm_num at hlog h2 htotal ⊢
  linarith

end Erdos126
