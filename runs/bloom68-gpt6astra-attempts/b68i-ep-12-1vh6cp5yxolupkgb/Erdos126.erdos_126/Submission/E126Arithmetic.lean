import FormalConjecturesUtil

/-! Arithmetic bottleneck prototypes: valuation maxima and the primitive determinant trick. -/
namespace E126Architecture
open Finset

lemma factorization_log (n : ℕ) :
    Real.log (n : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
  simpa only [Finsupp.sum, Nat.support_factorization] using Real.log_nat_eq_sum_factorization n

lemma factorization_divides {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ p, a.factorization p ≤ b.factorization p) : a ∣ b :=
  (Nat.factorization_le_iff_dvd ha hb).mp h

lemma lcm_factorization {I : Type*} (s : Finset I) (f : I → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) (p : ℕ) :
    (s.lcm f).factorization p = s.sup (fun i ↦ (f i).factorization p) :=
  Finset.factorization_lcm hf p

lemma lcm_factorization_attained {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (f : I → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) (p : ℕ) :
    ∃ i ∈ s, (s.lcm f).factorization p = (f i).factorization p := by
  rw [Finset.factorization_lcm hf p]
  obtain ⟨i, hi, heq⟩ := Finset.sup_mem_of_nonempty (f := fun i ↦ (f i).factorization p) hs
  exact ⟨i, hi, heq.symm⟩

/-- Work over ℤ for the determinant, then take natAbs at the arithmetic boundary. -/
lemma common_dvd_determinant (U V N M N' M' d : ℤ)
    (hUV : IsCoprime U V)
    (h₁ : d ∣ N * U + M * V) (h₂ : d ∣ N' * U + M' * V) :
    d ∣ N * M' - N' * M := by
  obtain ⟨r, s, hrs⟩ := hUV
  have h := dvd_add (dvd_mul_of_dvd_left h₁ (r * M' - s * N'))
    (dvd_mul_of_dvd_left h₂ (s * N - r * M))
  have heq : (N * U + M * V) * (r * M' - s * N') +
      (N' * U + M' * V) * (s * N - r * M) =
      (N * M' - N' * M) * (r * U + s * V) := by ring
  rw [heq, hrs, mul_one] at h
  exact h

/-- The valuation argument for (10): remove one maximizing anchor. -/
lemma valuation_sum_le_max_add_pairs {m : ℕ} (e : Fin m → ℕ) (j : Fin m)
    (hmax : ∀ i, e i ≤ e j) :
    (∑ i, e i) ≤ e j + ∑ i ∈ Finset.univ.erase j, min (e i) (e j) := by
  classical
  have h : ∀ i, min (e i) (e j) = e i := fun i ↦ Nat.min_eq_left (hmax i)
  simp only [h]
  rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ j)]

/-- Support size plus a bound on each prime-power part controls the whole number. -/
lemma supported_le_pow (n H : ℕ) (S : Finset ℕ) (hn : n ≠ 0) (hH : 1 ≤ H)
    (hS : n.primeFactors ⊆ S) (hpart : ∀ p ∈ n.primeFactors, p ^ n.factorization p ≤ H) :
    n ≤ H ^ S.card := by
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := Nat.prod_primeFactors_pow_factorization hn
    _ ≤ ∏ _p ∈ n.primeFactors, H := Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _) hpart
    _ = H ^ n.primeFactors.card := by simp
    _ ≤ H ^ S.card := Nat.pow_le_pow_right hH (Finset.card_le_card hS)

/-- The upper LCM bound used in the cutoff. No per-prime crude product of all anchors. -/
lemma lcm_le_pow_support {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (f : I → ℕ) (hf : ∀ i ∈ s, f i ≠ 0)
    (S : Finset ℕ) (hS : (s.lcm f).primeFactors ⊆ S)
    (H : ℕ) (hH : 1 ≤ H) (hbound : ∀ i ∈ s, f i ≤ H) :
    s.lcm f ≤ H ^ S.card := by
  apply supported_le_pow _ H S (Finset.lcm_ne_zero_iff.mpr hf) hH hS
  intro p hp
  obtain ⟨i, hi, heq⟩ := lcm_factorization_attained s hs f hf p
  rw [heq]
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ^ (f i).factorization p ∣ f i :=
    (hprime.pow_dvd_iff_le_factorization (hf i hi)).mpr le_rfl
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (hf i hi)) hdvd).trans (hbound i hi)

/-- Positive-coordinate determinant bound: the paper's factor 2 can be omitted. -/
lemma determinant_abs_le_square (N M N' M' H : ℝ)
    (hN : 0 ≤ N ∧ N ≤ H) (hM : 0 ≤ M ∧ M ≤ H)
    (hN' : 0 ≤ N' ∧ N' ≤ H) (hM' : 0 ≤ M' ∧ M' ≤ H) :
    |N * M' - N' * M| ≤ H^2 := by
  have h₁ : N * M' ≤ H^2 := by simpa [pow_two] using mul_le_mul hN.2 hM'.2 hM'.1 (hN.1.trans hN.2)
  have h₂ : N' * M ≤ H^2 := by simpa [pow_two] using mul_le_mul hN'.2 hM.2 hM.1 (hN'.1.trans hN'.2)
  exact abs_le.mpr ⟨by nlinarith [mul_nonneg hN.1 hM'.1], by nlinarith [mul_nonneg hN'.1 hM.1]⟩


end E126Architecture
