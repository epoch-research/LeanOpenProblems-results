import FormalConjecturesUtil

/-!
# Distinct primes for tags

A dyadic interval contains enough large primes to embed the tag type into it.
For any positive `D < M`, the product of the primes dividing `D` bounds the
number of exceptional tags, uniformly in `D`.
-/

namespace AP138.Numeric

/-- A natural-number version of Chebyshev's lower bound at `2 ^ m`. -/
private theorem dyadic_chebyshev {m : ℕ} (hm : 0 < m) :
    2 ^ m ≤ (Nat.primeCounting (2 ^ m) + 1) * m + 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi := Chebyshev.pi_ge (2 ^ m)
  push_cast at hpi
  rw [Real.log_pow] at hpi
  have hpi' := (div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hm) hlog)).mp hpi
  have hlog' : Real.log ((2 : ℝ) ^ m + 1) ≤ ((m : ℝ) + 1) * Real.log 2 := calc
    _ ≤ Real.log ((2 : ℝ) ^ (m + 1)) := by
      apply Real.log_le_log (by positivity)
      rw [pow_succ]
      linarith only [one_le_pow₀ (n := m) (by norm_num : (1 : ℝ) ≤ 2)]
    _ = _ := by rw [Real.log_pow, Nat.cast_add_one]
  have h : (2 : ℝ) ^ m ≤ ((Nat.primeCounting (2 ^ m) : ℝ) + 1) * m + 1 := by
    apply (mul_le_mul_iff_left₀ hlog).mp
    linarith only [hpi', hlog']
  exact_mod_cast h

/-- In a dyadic interval large enough to absorb the logarithmic loss in Chebyshev. -/
private theorem dyadic_primeCounting_ge {k : ℕ} (hk : 3 ≤ k) :
    2 ^ (k + 2) ≤ Nat.primeCounting (2 ^ (4 * k)) := by
  have hπ := dyadic_chebyshev (m := 4 * k) (by omega)
  by_contra! h
  have h4 : 4 * k ≤ 2 ^ (2 * k) := by
    simpa only [pow_mul, Nat.reducePow] using Nat.mul_le_pow (by decide : 4 ≠ 1) k
  have hmul := Nat.mul_le_mul (Nat.succ_le_of_lt h) h4
  rw [Nat.succ_eq_add_one, ← pow_add] at hmul
  have hgap := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show k + 2 + 2 * k + 1 ≤ 4 * k by omega)
  rw [pow_succ] at hgap
  have hpos : 1 < 2 ^ (k + 2 + 2 * k) := Nat.one_lt_two_pow (by omega)
  omega

/-- There are at least `2 ^ k` primes in `(a, 2 ^ m]` if `a ≤ 2 ^ k`
and `m ≥ 4 * k`, for `k ≥ 3`. -/
theorem dyadic_prime_supply {k a m : ℕ} (hk : 3 ≤ k) (ha : a ≤ 2 ^ k) (hm : 4 * k ≤ m) :
    2 ^ k ≤ ((Nat.primesLE (2 ^ m)).filter (fun p => a < p)).card := by
  let s := Nat.primesLE (2 ^ m)
  have htotal : 2 ^ (k + 2) ≤ s.card := by
    rw [Nat.primesLE_card_eq_primeCounting]
    exact (dyadic_primeCounting_ge hk).trans
      (Nat.monotone_primeCounting (Nat.pow_le_pow_right (by decide) hm))
  have hsmall : s.filter (fun p => ¬a < p) ⊆ Finset.range (a + 1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp (Finset.mem_filter.mp hp).2))
  have hcard : (s.filter (fun p => ¬a < p)).card ≤ a + 1 := by
    simpa only [Finset.card_range] using Finset.card_le_card hsmall
  have hsplit := Finset.card_filter_add_card_filter_not (s := s) (fun p => a < p)
  change 2 ^ k ≤ (s.filter (fun p => a < p)).card
  rw [pow_succ, pow_succ] at htotal
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega

/-- The product of distinct primes dividing `D` is at most `D`. Hence if all the
primes in `S` are at least `q`, `q` raised to the number of divisors in `S` is at most `D`. -/
theorem pow_card_filter_dvd_le {D q : ℕ} (hD : D ≠ 0) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (hq : ∀ p ∈ S, q ≤ p) :
    q ^ (S.filter (fun p => p ∣ D)).card ≤ D := by
  let T := S.filter (fun p => p ∣ D)
  have hsub : T ⊆ D.primeFactors := by
    intro p hp
    obtain ⟨hpS, hpD⟩ := Finset.mem_filter.mp hp
    exact (hS p hpS).mem_primeFactors hpD hD
  calc
    q ^ T.card = ∏ _p ∈ T, q := (Finset.prod_const q).symm
    _ ≤ ∏ p ∈ T, p := Finset.prod_le_prod' (fun p hp => hq p (Finset.mem_filter.mp hp).1)
    _ ≤ D := Nat.le_of_dvd (Nat.pos_of_ne_zero hD) <|
      (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hsub).trans (Nat.prod_primeFactors_dvd D)

/-- Assign large, distinct primes to the tags so that few assigned primes divide
any one positive `D < M`. -/
theorem primes_for_tags {Z : Type*} [Fintype Z] {n k M : ℕ}
    (hn : 40 ≤ n) (hk : k = n ^ 30) (hZ : Fintype.card Z ≤ 2 ^ (n ^ 13))
    (hM : M < 2 ^ (n ^ 20)) :
    ∃ p : Z → ℕ, (∀ z, (p z).Prime) ∧ (∀ z, k < p z) ∧ (∀ z, p z ≤ 2 ^ (n ^ 14)) ∧
      ∀ D, 0 < D → D < M → (Finset.univ.filter (fun z : Z => p z ∣ D)).card ≤ n ^ 8 := by
  have hn0 : 0 < n := by omega
  have hkq : k ≤ 2 ^ (n ^ 13) := calc
    k = n ^ 30 := hk
    _ ≤ (2 ^ n) ^ 30 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (n * 30) := (pow_mul _ _ _).symm
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      calc
        n * 30 ≤ n ^ 2 := by
          simpa only [pow_two] using Nat.mul_le_mul_left n (show 30 ≤ n by omega)
        _ ≤ n ^ 13 := Nat.pow_le_pow_right hn0 (by decide)
  let S := (Nat.primesLE (2 ^ (n ^ 14))).filter (fun r => 2 ^ (n ^ 13) < r)
  have hS : 2 ^ (n ^ 13) ≤ S.card := by
    apply dyadic_prime_supply
    · exact (show 3 ≤ n by omega).trans (Nat.le_self_pow (by decide) n)
    · exact le_rfl
    · calc
        4 * n ^ 13 ≤ n * n ^ 13 := Nat.mul_le_mul_right _ (by omega)
        _ = n ^ 14 := (pow_succ' n 13).symm
  obtain ⟨p, hp⟩ := Function.Embedding.exists_of_card_le_finset (hZ.trans hS)
  have hmem (z : Z) : p z ∈ S := hp (Set.mem_range_self z)
  have hs (r : ℕ) (hr : r ∈ S) : (r ≤ 2 ^ (n ^ 14) ∧ r.Prime) ∧ 2 ^ (n ^ 13) < r := by
    simpa only [S, Finset.mem_filter, Nat.mem_primesLE] using hr
  refine ⟨p, fun z => (hs _ (hmem z)).1.2, fun z => hkq.trans_lt (hs _ (hmem z)).2,
    fun z => (hs _ (hmem z)).1.1, ?_⟩
  intro D hD hDM
  have hcard : (Finset.univ.filter (fun z : Z => p z ∣ D)).card ≤
      (S.filter (fun r => r ∣ D)).card := by
    refine Finset.card_le_card_of_injOn p ?_ p.injective.injOn
    intro z hz
    exact Finset.mem_filter.mpr ⟨hmem z, (Finset.mem_filter.mp hz).2⟩
  have hprod := (pow_card_filter_dvd_le hD.ne' S (fun r hr => (hs r hr).1.2)
    (fun r hr => (hs r hr).2.le)).trans_lt (hDM.trans hM)
  rw [← pow_mul, Nat.pow_lt_pow_iff_right (by decide : 1 < 2),
    show n ^ 20 = n ^ 13 * n ^ 7 from pow_add n 13 7] at hprod
  exact hcard.trans ((Nat.lt_of_mul_lt_mul_left hprod).le.trans
    (Nat.pow_le_pow_right hn0 (by decide)))

end AP138.Numeric
