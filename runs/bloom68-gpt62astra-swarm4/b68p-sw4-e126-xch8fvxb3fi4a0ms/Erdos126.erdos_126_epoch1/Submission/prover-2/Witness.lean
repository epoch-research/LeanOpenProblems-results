import Submission.Height

/-! # Detecting a large prime-power cancellation on a long edge -/

namespace Erdos126

/-- The logarithm of an integer supported on a set of primes. -/
theorem log_of_factors_subset {S : Finset ℕ} {n : ℕ} (hn : n ≠ 0)
    (hs : n.primeFactors ⊆ S) : Real.log n = ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p := by
  calc Real.log n = Real.log ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℝ) :=
    congrArg (fun t : ℕ => Real.log t) (Nat.prod_primeFactors_pow_factorization hn)
    _ = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
      push_cast
      rw [Real.log_prod]
      · simp_rw [Real.log_pow]
      · intro p hp; exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
    _ = _ := by
      apply Finset.sum_subset hs
      intro p hp hp'
      have h := Finsupp.notMem_support_iff.mp (show p ∉ n.factorization.support from hp')
      simp [h]

/-- Bound the contribution of each allowed prime's maximum layer. -/
theorem log_layer_le {p D : ℕ} (hD : 0 < D) :
    (Nat.log p D : ℝ) * Real.log p ≤ Real.log D := by
  by_cases hp : 1 < p
  · rw [← Real.log_pow]
    apply Real.log_le_log (pow_pos (by exact_mod_cast (show 0 < p by omega)) _)
    exact_mod_cast Nat.pow_le_of_le_log hD.ne' (le_refl (Nat.log p D))
  · have h := Real.log_nonneg (x := D) (by exact_mod_cast hD)
    rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> simpa using h

/-- In a distant pair there is an individual prime at a layer substantially beyond
both the common valuation and the unavoidable first layer for the prime 2. -/
theorem far_prime_witness {S : Finset ℕ} {D x y : ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hx : 0 < x) (hy : 0 < y) (hsm : (x+y).primeFactors ⊆ S)
    (hD : 16 < D) (hupper : ht x y ≤ D) (hfar : D ≤ ht x y * ht x y) :
    ∃ q ∈ S, ∃ m : ℕ, m ≤ Nat.log q D ∧
      min (x.factorization q) (y.factorization q) + m ≤ (y+x).factorization q ∧
      (if q=2 then 1 else 0) < m ∧
      Real.log D ≤ 4*(S.card:ℝ)*(((m:ℝ)-(if q=2 then 1 else 0))*Real.log q) := by
  classical
  let t := ht x y
  have ht0 : 0 < t := by by_contra! h; change D ≤ t*t at hfar; simp [Nat.eq_zero_of_le_zero h] at hfar; omega
  have hd0 : 0 < D := by omega
  have htdiv : t ∣ x+y := Dvd.intro _ (ht_mul_gcd x y)
  have hls := log_of_factors_subset ht0.ne'
    (S := S) (fun p hp => hsm (Nat.primeFactors_mono htdiv (show x+y ≠ 0 by omega) hp))
  let val := fun (p : ℕ) => (((t.factorization p : ℝ) - (if p=2 then 1 else 0))*Real.log p)
  have hdiff : ∑ p ∈ S, val p = Real.log t - (if 2 ∈ S then Real.log 2 else 0) := by
    rw [hls]
    dsimp [val]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    congr 1
    convert Finset.sum_ite_eq' S 2 (fun p : ℕ => Real.log p) using 1
    · apply Finset.sum_congr rfl
      intro p hp
      by_cases he : p=2 <;> simp [he]
    · norm_num
  have hLD : 4 * Real.log 2 < Real.log D := by
    have eqn : 4 * Real.log 2 = Real.log ((2:ℝ)^4) := by rw [Real.log_pow]; norm_num
    rw [eqn]; apply Real.log_lt_log (by norm_num)
    norm_num; exact_mod_cast hD
  have hLDpos : 0 < Real.log D := Real.log_pos (by exact_mod_cast (show 1 < D by omega))
  have hf : Real.log D ≤ 2 * Real.log t := by
    have ht' : (D:ℝ) ≤ (t:ℝ)^2 := by exact_mod_cast (by simpa [t, pow_two] using hfar : D ≤ t^2)
    simpa [Real.log_pow] using (Real.log_le_log (by exact_mod_cast hd0) ht')
  have htotal : Real.log D ≤ 4 * ∑ p ∈ S, val p := by
    rw [hdiff]
    split_ifs <;> linarith
  obtain ⟨q,hq,hmx⟩ := S.exists_max_image val (by
    by_contra! h
    simp [h] at htotal
    linarith)
  have hm : (∑ p ∈ S, val p) ≤ (S.card:ℝ)*val q := by
    simpa using S.sum_le_card_nsmul val (val q) hmx
  have hw : Real.log D ≤ 4*(S.card:ℝ)*val q := by linarith
  have hvq : 0 < val q := by
    by_contra! hh
    have ha := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*(S.card:ℝ) by positivity) hh
    linarith
  have hfactor : min (x.factorization q) (y.factorization q) + t.factorization q =
      (y+x).factorization q := by
    have hg := congrArg (fun u : ℕ => u.factorization q) (ht_mul_gcd x y)
    change (t * x.gcd y).factorization q = (x+y).factorization q at hg
    rw [Nat.factorization_mul ht0.ne' (Nat.gcd_pos_of_pos_left _ hx).ne', Nat.factorization_gcd hx.ne' hy.ne',
        Finsupp.add_apply, Finsupp.inf_apply] at hg
    simpa only [Nat.add_comm] using hg
  refine ⟨q,hq,t.factorization q, ?_,hfactor.le, ?_,hw⟩
  · apply Nat.le_log_of_pow_le (hS q hq).one_lt
    exact (Nat.le_of_dvd ht0 (((hS q hq).pow_dvd_iff_le_factorization ht0.ne').mpr le_rfl)).trans hupper
  · have hqpos : 0 < Real.log q := Real.log_pos (by exact_mod_cast (hS q hq).one_lt)
    have hsv : (0 : ℝ) < (t.factorization q : ℝ) - (if q=2 then 1 else 0) :=
      pos_of_mul_pos_left hvq hqpos.le
    by_cases he : q = 2 <;> simp [he] at hsv ⊢ <;> exact_mod_cast hsv

end Erdos126
