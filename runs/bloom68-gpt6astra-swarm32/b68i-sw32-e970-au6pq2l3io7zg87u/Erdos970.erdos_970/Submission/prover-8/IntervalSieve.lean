import FormalConjecturesUtil
import Submission.BooleanSieve

/-!
# An exact-remainder sieve for intervals

A Boolean lower-sieve polynomial with a positive Bernoulli main term gives an
integer-interval avoidance bound as soon as its coefficient `ℓ¹` norm is smaller
than the length times the main term. This file does not supply asymptotic
certificates or use the Erdős970 conjecture.
-/

open scoped BigOperators

namespace JacobsthalIntervalSieve

lemma divisibility_count_error (a : ℤ) (L d : ℕ) (hd : 0 < d) :
    |(({x ∈ Finset.Ico a (a + L) | (d : ℤ) ∣ x}.card : ℕ) : ℝ) -
      (L : ℝ) / d| < 1 := by
  have hdI : (0 : ℤ) < d := by exact_mod_cast hd
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
  have hab : (a : ℚ) / d ≤ ((a + L : ℤ) : ℚ) / d := by
    apply div_le_div_of_nonneg_right _ hdQ.le
    push_cast
    exact le_add_of_nonneg_right (Nat.cast_nonneg L)
  have hc := Int.Ico_filter_dvd_card a (a + L) hdI
  simp only [Int.cast_natCast] at hc
  rw [max_eq_left (sub_nonneg.mpr (Int.ceil_mono hab))] at hc
  have hcQ : ({x ∈ Finset.Ico a (a + L) | (d : ℤ) ∣ x}.card : ℚ) =
      (⌈((a + L : ℤ) : ℚ) / d⌉ : ℚ) - (⌈(a : ℚ) / d⌉ : ℚ) := by
    exact_mod_cast hc
  have heq : ((a + L : ℤ) : ℚ) / d - (a : ℚ) / d = (L : ℚ) / d := by
    push_cast
    ring
  have ha0 := Int.le_ceil ((a : ℚ) / d)
  have ha1 := Int.ceil_lt_add_one ((a : ℚ) / d)
  have hb0 := Int.le_ceil (((a + L : ℤ) : ℚ) / d)
  have hb1 := Int.ceil_lt_add_one (((a + L : ℤ) : ℚ) / d)
  have hq : |({x ∈ Finset.Ico a (a + L) | (d : ℤ) ∣ x}.card : ℚ) -
      (L : ℚ) / d| < 1 := by
    rw [abs_sub_lt_iff]
    constructor <;> linarith
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_one]
    using (Rat.cast_lt (K := ℝ)).mpr hq

lemma prime_product_dvd_iff (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) (x : ℤ) :
    (∏ p ∈ D, (p : ℤ)) ∣ x ↔ ∀ p ∈ D, (p : ℤ) ∣ x := by
  constructor
  · intro hd p hp
    exact (Finset.dvd_prod_of_mem (fun p : ℕ => (p : ℤ)) hp).trans hd
  · intro hd
    apply Finset.prod_dvd_of_coprime _ hd
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (hD p hp) (hD q hq)).mpr hpq).isCoprime

lemma subset_prime_hits_iff {P D : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hDP : D ⊆ P) (x : ℤ) :
    D ⊆ P.filter (fun p => (p : ℤ) ∣ x) ↔ (∏ p ∈ D, (p : ℤ)) ∣ x := by
  rw [prime_product_dvd_iff D (fun p hp => hP p (hDP hp)) x]
  constructor
  · intro h p hp
    exact (Finset.mem_filter.mp (h hp)).2
  · intro h p hp
    exact Finset.mem_filter.mpr ⟨hDP hp, h p hp⟩

/-- An exact all-divisor `ℓ¹` lower-sieve certificate forces an avoided integer. -/
theorem exists_avoiding_of_lower_sieve (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (w : Finset ℕ → ℝ) (L : ℕ)
    (hminorant : ∀ T : Finset ℕ, T ⊆ P → T.Nonempty →
      (∑ D ∈ T.powerset, w D) ≤ 0)
    (hmain : (∑ D ∈ P.powerset, |w D|) <
      (L : ℝ) * (∑ D ∈ P.powerset, w D / (∏ p ∈ D, (p : ℝ))))
    (a : ℤ) :
    ∃ i : ℕ, i < L ∧ ∀ p ∈ P, ¬(p : ℤ) ∣ a + i := by
  let I : Finset ℤ := Finset.Ico a (a + L)
  let H : ℤ → Finset ℕ := fun x => P.filter fun p => (p : ℤ) ∣ x
  have hH (x : ℤ) (_hx : x ∈ I) : H x ⊆ P := Finset.filter_subset _ _
  have hI : I.card = L := by simp [I, Int.card_Ico]
  have hcount (D : Finset ℕ) (hD : D ∈ P.powerset) :
      |(JacobsthalBooleanSieve.incidenceCount I H D : ℝ) -
        (I.card : ℝ) * (∏ p ∈ D, (p : ℝ))⁻¹| ≤ 1 := by
    have hDP : D ⊆ P := Finset.mem_powerset.mp hD
    have heq : JacobsthalBooleanSieve.incidenceCount I H D =
        {x ∈ Finset.Ico a (a + L) | ((∏ p ∈ D, p : ℕ) : ℤ) ∣ x}.card := by
      unfold JacobsthalBooleanSieve.incidenceCount
      congr 1
      ext x
      simp only [Finset.mem_filter, I, H]
      rw [subset_prime_hits_iff hP hDP x]
      simp
    rw [heq, hI, ← Nat.cast_prod, ← div_eq_mul_inv]
    exact (divisibility_count_error a L (∏ p ∈ D, p)
      (Finset.prod_pos fun p hp => (hP p (hDP hp)).pos)).le
  obtain ⟨x, hx, hempty⟩ := JacobsthalBooleanSieve.exists_empty_of_unit_incidence_error
    P I H w (fun D => (∏ p ∈ D, (p : ℝ))⁻¹) hH hminorant hcount
    (by simpa only [hI, div_eq_mul_inv] using hmain)
  have hxa : 0 ≤ x - a := by
    have := (Finset.mem_Ico.mp hx).1
    omega
  have hxi : a + ((x - a).toNat : ℤ) = x := by
    rw [Int.toNat_of_nonneg hxa]
    ring
  refine ⟨(x - a).toNat, ?_, ?_⟩
  · rw [Int.toNat_lt hxa]
    have := (Finset.mem_Ico.mp hx).2
    omega
  · intro p hp hd
    have hmem : p ∈ H x := by
      apply Finset.mem_filter.mpr
      exact ⟨hp, by simpa only [hxi] using hd⟩
    simp only [hempty, Finset.notMem_empty] at hmem

/-- Specialized arithmetic form of the certificate: no missing prime-divisor hypotheses. -/
theorem exists_coprime_of_lower_sieve (n : ℕ) (hn : 0 < n)
    (w : Finset ℕ → ℝ) (L : ℕ)
    (hminorant : ∀ T : Finset ℕ, T ⊆ n.primeFactors → T.Nonempty →
      (∑ D ∈ T.powerset, w D) ≤ 0)
    (hmain : (∑ D ∈ n.primeFactors.powerset, |w D|) <
      (L : ℝ) * (∑ D ∈ n.primeFactors.powerset, w D / (∏ p ∈ D, (p : ℝ))))
    (a : ℤ) :
    ∃ i : ℕ, i < L ∧ (a + i).natAbs.Coprime n := by
  obtain ⟨i, hi, havoid⟩ := exists_avoiding_of_lower_sieve n.primeFactors
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) w L hminorant hmain a
  refine ⟨i, hi, Nat.coprime_of_dvd ?_⟩
  intro p hp hpa hpn
  exact havoid p (hp.mem_primeFactors hpn hn.ne') (Int.natCast_dvd.mpr hpa)

end JacobsthalIntervalSieve
