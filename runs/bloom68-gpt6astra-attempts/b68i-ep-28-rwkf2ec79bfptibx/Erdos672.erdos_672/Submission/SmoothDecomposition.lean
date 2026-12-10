import Submission.PrimeAnchor

/-!
# Exact smooth/rough decomposition of a primitive AP power product

Auxiliary reductions for Erdős problem 672, not a resolution of that problem.
The smooth factor retains the *full* valuation at every prime below the length.
The rough root uses the complementary valuations divided by the power exponent.
-/

set_option autoImplicit false

namespace Erdos672SmoothDecomposition

open scoped BigOperators

/-- The full part of `m` supported on primes strictly below `k`. -/
def smoothPart (k m : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range k).filter Nat.Prime, p ^ m.factorization p

/-- The canonical rough root, with complementary exponents divided by `r`.
It is an exact root when these exponents are divisible by `r`. -/
def roughRoot (k r m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => k ≤ p), p ^ (m.factorization p / r)

private theorem prime_prod_pos (s : Finset ℕ) (e : ℕ → ℕ)
    (hs : ∀ p ∈ s, p.Prime) : 0 < ∏ p ∈ s, p ^ e p :=
  Finset.prod_pos fun p hp => pow_pos (hs p hp).pos _

private theorem factorization_prime_prod (s : Finset ℕ) (e : ℕ → ℕ)
    (hs : ∀ p ∈ s, p.Prime) (p : ℕ) :
    (∏ t ∈ s, t ^ e t).factorization p = if p ∈ s then e p else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun t ht => pow_ne_zero _ (hs t ht).ne_zero)]
  calc
    (∑ t ∈ s, (t ^ e t).factorization p) =
        ∑ t ∈ s, if t = p then e p else 0 := by
      apply Finset.sum_congr rfl
      intro t ht
      by_cases htp : t = p
      · subst t
        rw [if_pos rfl]
        exact Nat.factorization_pow_self (hs p ht)
      · simp [(hs t ht).factorization_pow, htp, Ne.symm htp]
    _ = _ := by simp

theorem smoothPart_pos (k m : ℕ) : 0 < smoothPart k m :=
  prime_prod_pos _ _ fun _ hp => (Finset.mem_filter.mp hp).2

theorem roughRoot_pos (k r m : ℕ) : 0 < roughRoot k r m :=
  prime_prod_pos _ _ fun _ hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

/-- Exact valuations of the canonical smooth factor. -/
theorem factorization_smoothPart (k m p : ℕ) :
    (smoothPart k m).factorization p = if p < k then m.factorization p else 0 := by
  rw [smoothPart, factorization_prime_prod _ _
    (fun _ hp => (Finset.mem_filter.mp hp).2)]
  by_cases hp : p.Prime
  · simp [Finset.mem_filter, hp]
  · simp [Finset.mem_filter, hp, Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Exact valuations of the canonical rough root. -/
theorem factorization_roughRoot (k r m p : ℕ) :
    (roughRoot k r m).factorization p =
      if k ≤ p then m.factorization p / r else 0 := by
  rw [roughRoot, factorization_prime_prod _ _
    (fun _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)]
  by_cases hp : p ∈ m.primeFactors
  · simp [hp]
  · have hz : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    simp [hp, hz]

theorem prime_dvd_smoothPart_lt {k m p : ℕ} (hp : p.Prime)
    (hdiv : p ∣ smoothPart k m) : p < k := by
  have hv := hp.factorization_pos_of_dvd (smoothPart_pos k m).ne' hdiv
  rw [factorization_smoothPart] at hv
  by_contra h
  simp [h] at hv

theorem le_prime_dvd_roughRoot {k r m p : ℕ} (hp : p.Prime)
    (hdiv : p ∣ roughRoot k r m) : k ≤ p := by
  have hv := hp.factorization_pos_of_dvd (roughRoot_pos k r m).ne' hdiv
  rw [factorization_roughRoot] at hv
  by_contra h
  simp [h] at hv

/-- Generic exact decomposition when the large-prime exponents are multiples of `r`. -/
theorem smoothPart_mul_roughRoot_pow {k r m : ℕ} (hm : 0 < m)
    (hdiv : ∀ p, p.Prime → k ≤ p → r ∣ m.factorization p) :
    m = smoothPart k m * roughRoot k r m ^ r := by
  apply Nat.eq_of_factorization_eq hm.ne'
    (mul_ne_zero (smoothPart_pos k m).ne' (pow_ne_zero _ (roughRoot_pos k r m).ne'))
  intro p
  rw [Nat.factorization_mul (smoothPart_pos k m).ne'
      (pow_ne_zero _ (roughRoot_pos k r m).ne'), Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    factorization_smoothPart, factorization_roughRoot]
  by_cases hpk : p < k
  · simp [hpk, Nat.not_le.mpr hpk]
  · rw [if_neg hpk, if_pos (Nat.le_of_not_gt hpk), zero_add]
    by_cases hp : p.Prime
    · exact (Nat.mul_div_cancel' (hdiv p hp (Nat.le_of_not_gt hpk))).symm
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- The canonical decomposition holds at every index, before any anchors are deleted. -/
theorem term_eq_smoothPart_mul_roughRoot_pow {n d k q r i : ℕ}
    (hn : 0 < n) (hcop : n.gcd d = 1) (hi : i < k)
    (hpow : (∏ j ∈ Finset.range k, (n + j * d)) = q ^ r) :
    n + i * d = smoothPart k (n + i * d) * roughRoot k r (n + i * d) ^ r := by
  apply smoothPart_mul_roughRoot_pow (by omega)
  intro p hp hkp
  rw [Nat.factorization_def _ hp]
  exact Erdos672PrimeAnchor.large_prime_exponent_dvd_of_product_pow_primitive
    hn hcop hp hkp hi hpow

/-- The rough root divides every positive original number (also for `r = 0`). -/
theorem roughRoot_dvd {k r m : ℕ} (hm : 0 < m) : roughRoot k r m ∣ m := by
  apply (Nat.factorization_le_iff_dvd (roughRoot_pos k r m).ne' hm.ne').mp
  intro p
  rw [factorization_roughRoot]
  split_ifs
  · exact Nat.div_le_self _ _
  · exact Nat.zero_le _

/-- Rough roots at distinct indices are coprime, even without the power-product hypothesis. -/
theorem roughRoot_coprime {n d k r i j : ℕ}
    (hn : 0 < n) (hcop : n.gcd d = 1) (hi : i < k) (hj : j < k) (hij : i ≠ j) :
    Nat.Coprime (roughRoot k r (n + i * d)) (roughRoot k r (n + j * d)) := by
  apply Nat.coprime_of_dvd
  intro p hp hpi hpj
  have hkp := le_prime_dvd_roughRoot hp hpi
  have hti : p ∣ n + i * d := hpi.trans (roughRoot_dvd (by omega))
  have htj : p ∣ n + j * d := hpj.trans (roughRoot_dvd (by omega))
  exact hij (Erdos672PrimeAnchor.large_prime_dvd_unique_primitive
    hcop hp hkp hj hi htj hti)

/-- Delete the union of one chosen anchor for each prime below the length. -/
def retained (k : ℕ) (c : ℕ → ℕ) : Finset ℕ :=
  Finset.range k \ ((Finset.range k).filter Nat.Prime).image c

theorem retained_subset (k : ℕ) (c : ℕ → ℕ) : retained k c ⊆ Finset.range k :=
  Finset.sdiff_subset

theorem retained_card_loss (k : ℕ) (c : ℕ → ℕ) :
    k - (retained k c).card ≤ ((Finset.range k).filter Nat.Prime).card := by
  have hle : k ≤ (retained k c).card +
      (((Finset.range k).filter Nat.Prime).image c).card := by
    simpa only [retained, Finset.card_range] using
      (Finset.card_le_card_sdiff_add_card (s := Finset.range k)
        (t := ((Finset.range k).filter Nat.Prime).image c))
  have himage := Finset.card_image_le (s := (Finset.range k).filter Nat.Prime) (f := c)
  omega

/-- Simultaneously choose maximal-valuation anchors. This includes the empty interval. -/
theorem exists_maximal_anchors (n d k : ℕ) :
    ∃ c : ℕ → ℕ, ∀ p ∈ (Finset.range k).filter Nat.Prime,
      c p < k ∧ ∀ i < k,
        padicValNat p (n + i * d) ≤ padicValNat p (n + c p * d) := by
  classical
  by_cases hk : 0 < k
  · refine ⟨fun p => Classical.choose
      (Erdos672PrimeAnchor.exists_valuation_anchor n d p hk), ?_⟩
    intro p _
    exact Classical.choose_spec (Erdos672PrimeAnchor.exists_valuation_anchor n d p hk)
  · have hk0 : k = 0 := by omega
    subst k
    exact ⟨fun _ => 0, by simp⟩

/-- Deleting all small-prime anchors makes the product of the full smooth parts
 divide `(k - 1)!`. No power-product hypothesis is needed for this step. -/
theorem smoothPart_prod_dvd_factorial_of_anchors {n d k : ℕ}
    (hn : 0 < n) (hcop : n.gcd d = 1) (c : ℕ → ℕ)
    (hc : ∀ p ∈ (Finset.range k).filter Nat.Prime,
      c p < k ∧ ∀ i < k,
        padicValNat p (n + i * d) ≤ padicValNat p (n + c p * d)) :
    (∏ i ∈ retained k c, smoothPart k (n + i * d)) ∣ (k - 1).factorial := by
  apply (Nat.factorization_le_iff_dvd
    (Finset.prod_ne_zero_iff.mpr (fun i _ => (smoothPart_pos k (n + i * d)).ne'))
    (Nat.factorial_ne_zero _)).mp
  intro p
  rw [Nat.factorization_prod_apply (fun i _ => (smoothPart_pos k (n + i * d)).ne')]
  by_cases hpk : p < k
  · simp_rw [factorization_smoothPart, if_pos hpk]
    by_cases hp : p.Prime
    · by_cases hpd : p ∣ d
      · have hz (i : ℕ) : (n + i * d).factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hpi =>
            Erdos672PrimeAnchor.prime_not_dvd_step_of_dvd_term hcop hp hpi hpd
        simp_rw [hz]
        simp
      · have hpmem : p ∈ (Finset.range k).filter Nat.Prime := by simp [hpk, hp]
        obtain ⟨hck, hmax⟩ := hc p hpmem
        have hsub : retained k c ⊆ (Finset.range k).erase (c p) := by
          intro i hi
          obtain ⟨hik, hnot⟩ := Finset.mem_sdiff.mp hi
          refine Finset.mem_erase.mpr ⟨?_, hik⟩
          intro hic
          exact hnot (Finset.mem_image.mpr ⟨p, hpmem, hic.symm⟩)
        calc
          (∑ i ∈ retained k c, (n + i * d).factorization p) ≤
              ∑ i ∈ (Finset.range k).erase (c p), (n + i * d).factorization p :=
            Finset.sum_le_sum_of_subset hsub
          _ = padicValNat p (∏ i ∈ (Finset.range k).erase (c p), (n + i * d)) := by
            rw [Erdos672PrimeAnchor.valuation_prod hp _ _ (by intros; omega)]
            simp_rw [Nat.factorization_def _ hp]
          _ = padicValNat p ((c p).factorial * (k - 1 - c p).factorial) :=
            Erdos672PrimeAnchor.valuation_prod_erase_eq_factorials hn hp hpd hck hmax
          _ ≤ (k - 1).factorial.factorization p := by
            rw [← Nat.factorization_def _ hp]
            exact (Nat.factorization_le_iff_dvd
              (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
              (Nat.factorial_ne_zero _)).mpr
                (Nat.factorial_mul_factorial_dvd_factorial (by omega)) p
    · simp_rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      simp
  · simp_rw [factorization_smoothPart, if_neg hpk]
    simp

/-- The anchor-deletion conclusion on its own, for any positive primitive AP. -/
theorem exists_anchor_deletion {n d k : ℕ} (hn : 0 < n) (hcop : n.gcd d = 1) :
    ∃ c : ℕ → ℕ,
      (∀ p ∈ (Finset.range k).filter Nat.Prime,
        c p < k ∧ ∀ i < k,
          padicValNat p (n + i * d) ≤ padicValNat p (n + c p * d)) ∧
      retained k c ⊆ Finset.range k ∧
      k - (retained k c).card ≤ ((Finset.range k).filter Nat.Prime).card ∧
      (∏ i ∈ retained k c, smoothPart k (n + i * d)) ∣ (k - 1).factorial := by
  obtain ⟨c, hc⟩ := exists_maximal_anchors n d k
  exact ⟨c, hc, retained_subset k c, retained_card_loss k c,
    smoothPart_prod_dvd_factorial_of_anchors hn hcop c hc⟩

/-- All conclusions of the exact decomposition, with its canonical factors and
 an explicit maximal-anchor description of the retained set. -/
structure Decomposition (n d k r : ℕ) (A z : ℕ → ℕ) (J : Finset ℕ) : Prop where
  subset : J ⊆ Finset.range k
  smooth_eq : ∀ i, A i = smoothPart k (n + i * d)
  root_eq : ∀ i, z i = roughRoot k r (n + i * d)
  pos : ∀ i ∈ J, 0 < A i ∧ 0 < z i
  term_eq : ∀ i ∈ J, n + i * d = A i * z i ^ r
  smooth : ∀ i ∈ J, ∀ p, p.Prime → p ∣ A i → p < k
  rough : ∀ i ∈ J, ∀ p, p.Prime → p ∣ z i → k ≤ p
  coprime : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Nat.Coprime (z i) (z j)
  factorial_dvd : (∏ i ∈ J, A i) ∣ (k - 1).factorial
  card_loss : k - J.card ≤ ((Finset.range k).filter Nat.Prime).card
  anchors : ∃ c : ℕ → ℕ, J = retained k c ∧
    ∀ p ∈ (Finset.range k).filter Nat.Prime,
      c p < k ∧ ∀ i < k,
        padicValNat p (n + i * d) ≤ padicValNat p (n + c p * d)

/-- A hypothetical positive primitive AP power product admits the exact canonical
 smooth/rough decomposition after deleting at most one maximal anchor per small prime.
 This is an auxiliary reduction only, not a nonexistence theorem for such products. -/
theorem exists_smooth_decomposition {n d k q r : ℕ}
    (hn : 0 < n) (_hr : 0 < r) (hcop : n.gcd d = 1)
    (hpow : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ r) :
    ∃ (A z : ℕ → ℕ) (J : Finset ℕ), Decomposition n d k r A z J := by
  obtain ⟨c, hc, hsub, hcard, hfact⟩ := exists_anchor_deletion hn hcop (k := k)
  refine ⟨fun i => smoothPart k (n + i * d),
    fun i => roughRoot k r (n + i * d), retained k c, ?_⟩
  refine {
    subset := hsub
    smooth_eq := fun _ => rfl
    root_eq := fun _ => rfl
    pos := fun i _ => ⟨smoothPart_pos k _, roughRoot_pos k r _⟩
    term_eq := ?_
    smooth := fun _ _ _ hp hd => prime_dvd_smoothPart_lt hp hd
    rough := fun _ _ _ hp hd => le_prime_dvd_roughRoot hp hd
    coprime := ?_
    factorial_dvd := hfact
    card_loss := hcard
    anchors := ⟨c, rfl, hc⟩ }
  · intro i hi
    exact term_eq_smoothPart_mul_roughRoot_pow hn hcop (Finset.mem_range.mp (hsub hi)) hpow
  · intro i hi j hj hij
    exact roughRoot_coprime hn hcop (Finset.mem_range.mp (hsub hi))
      (Finset.mem_range.mp (hsub hj)) hij

end Erdos672SmoothDecomposition
