import Submission.PrimePrefixMajorant

/-!
# Finite-family counting for the divisor sieve

Double counting transfers the short and smooth divisor counts to the supplied
congruence bounds. The exceptional set is counted by its large smooth divisor.
-/

open Finset

namespace Erdos975.DivisorSieve

open DivisorReduction

theorem harmonicWeight_nonneg (ρ : ℕ → ℕ) (N : ℕ) : 0 ≤ harmonicWeight ρ N :=
  sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem one_le_harmonicWeight (ρ : ArithmeticFunction ℕ) (hρ : ρ.IsMultiplicative)
    {N : ℕ} (hN : 1 ≤ N) : 1 ≤ harmonicWeight ρ N := by
  have h := single_le_sum (f := fun q : ℕ => (ρ q : ℝ) / q)
    (fun q _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (mem_Icc.mpr ⟨le_rfl, hN⟩)
  simpa only [harmonicWeight, hρ.map_one, Nat.cast_one, div_one] using h

/-- A finite family may contain repeated values. Only positivity of its values
and the stated divisibility-count bound are needed for this transfer. -/
theorem family_divisor_inter_sum_le {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    (ρ : ℕ → ℕ) (N : ℕ) (lam : ℝ)
    (hm : ∀ i ∈ s, 0 < m i)
    (hcount : ∀ q ∈ Icc 1 N,
      ((s.filter fun i => q ∣ m i).card : ℝ) ≤ lam * N * ((ρ q : ℝ) / q))
    (Q : Finset ℕ) (hQ : Q ⊆ Icc 1 N) :
    (∑ i ∈ s, (((m i).divisors ∩ Q).card : ℝ)) ≤
      lam * N * ∑ q ∈ Q, (ρ q : ℝ) / q := by
  classical
  have heq (i : ι) (hi : i ∈ s) :
      (m i).divisors ∩ Q = Q.filter fun q => q ∣ m i := by
    ext q
    simp only [mem_inter, Nat.mem_divisors, mem_filter]
    constructor
    · rintro ⟨⟨hd, _⟩, hq⟩
      exact ⟨hq, hd⟩
    · rintro ⟨hq, hd⟩
      exact ⟨⟨hd, (hm i hi).ne'⟩, hq⟩
  calc
    _ = ∑ i ∈ s, ∑ q ∈ Q, if q ∣ m i then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [heq i hi, card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    _ = ∑ q ∈ Q, ((s.filter fun i => q ∣ m i).card : ℝ) := by
      rw [sum_comm]
      simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    _ ≤ ∑ q ∈ Q, lam * N * ((ρ q : ℝ) / q) :=
      sum_le_sum fun q hq => hcount q (hQ hq)
    _ = _ := (mul_sum _ _ _).symm

theorem family_small_sum_le {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    (ρ : ℕ → ℕ) (N : ℕ) (lam : ℝ)
    (hm : ∀ i ∈ s, 0 < m i)
    (hcount : ∀ q ∈ Icc 1 N,
      ((s.filter fun i => q ∣ m i).card : ℝ) ≤ lam * N * ((ρ q : ℝ) / q)) :
    (∑ i ∈ s, (smallCount (m i) N : ℝ)) ≤ lam * N * harmonicWeight ρ N := by
  have heq (i : ι) : (m i).divisors ∩ Icc 1 N =
      (m i).divisors.filter fun q => q ≤ N := by
    ext q
    simp only [mem_inter, mem_Icc, mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.2⟩,
      fun h => ⟨h.1, Nat.pos_of_mem_divisors h.1, h.2⟩⟩
  simpa only [heq, smallCount, harmonicWeight] using
    family_divisor_inter_sum_le s m ρ N lam hm hcount (Icc 1 N) Subset.rfl

theorem family_smooth_sum_le {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    (ρ : ℕ → ℕ) (N r : ℕ) (lam : ℝ)
    (hm : ∀ i ∈ s, 0 < m i)
    (hcount : ∀ q ∈ Icc 1 N,
      ((s.filter fun i => q ∣ m i).card : ℝ) ≤ lam * N * ((ρ q : ℝ) / q)) :
    (∑ i ∈ s, (smoothCount (m i) N r : ℝ)) ≤
      lam * N * ∑ q ∈ smoothModuli N r, (ρ q : ℝ) / q :=
  family_divisor_inter_sum_le s m ρ N lam hm hcount (smoothModuli N r)
    (filter_subset _ _)

theorem HasLargeSmoothDivisor.smoothCount_pos {m N r : ℕ}
    (h : HasLargeSmoothDivisor m N r) : 0 < smoothCount m N r := by
  obtain ⟨q, hqm, hqN, hq2, hs⟩ := h
  have hq1 := Nat.pos_of_mem_divisors hqm
  exact card_pos.mpr ⟨q, mem_inter.mpr ⟨hqm,
    (mem_smoothModuli N r q).mpr ⟨hq1, hqN,
      hq2.trans_le (Nat.pow_le_pow_right hq1 (by decide : 2 ≤ 4)), hs⟩⟩⟩

open scoped Classical in
/-- A union bound for the exceptional family, retaining prime-power multiplicities. -/
theorem family_exception_count_le {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    (ρ : ℕ → ℕ) (N r : ℕ) (lam : ℝ)
    (hm : ∀ i ∈ s, 0 < m i)
    (hcount : ∀ q ∈ Icc 1 N,
      ((s.filter fun i => q ∣ m i).card : ℝ) ≤ lam * N * ((ρ q : ℝ) / q)) :
    ((s.filter fun i => HasLargeSmoothDivisor (m i) N r).card : ℝ) ≤
      lam * N * ∑ q ∈ smoothModuli N r, (ρ q : ℝ) / q := by
  classical
  apply le_trans _ (family_smooth_sum_le s m ρ N r lam hm hcount)
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply sum_le_sum
  intro i hi
  split_ifs with h
  · exact_mod_cast h.smoothCount_pos
  · exact Nat.cast_nonneg _

/-- The finite prime-prefix estimate, summed over an arbitrary family. The
exceptional values can be bounded by any common nonnegative number `T`. -/
theorem family_prefix_sum_le {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    (ρ : ℕ → ℕ) (K N R : ℕ) (lam T : ℝ)
    (hK : 1 ≤ K) (hN : 2 ≤ N) (hR : 2 ≤ R) (hT : 0 ≤ T)
    (hm : ∀ i ∈ s, 0 < m i) (hmK : ∀ i ∈ s, m i ≤ N ^ K)
    (hcount : ∀ q ∈ Icc 1 N,
      ((s.filter fun i => q ∣ m i).card : ℝ) ≤ lam * N * ((ρ q : ℝ) / q))
    (hbound : ∀ i ∈ s, HasLargeSmoothDivisor (m i) N R →
      ((m i).divisors.card : ℝ) ≤ T) :
    (∑ i ∈ s, ((m i).divisors.card : ℝ)) ≤
      (2 : ℝ) ^ (2 * K) * (lam * N * harmonicWeight ρ N) +
      (∑ r ∈ Ico 2 R, (2 : ℝ) ^ (K * (r + 1) + 1) *
        (lam * N * ∑ q ∈ smoothModuli N r, (ρ q : ℝ) / q)) +
      T * (lam * N * ∑ q ∈ smoothModuli N R, (ρ q : ℝ) / q) := by
  classical
  let E := fun i => HasLargeSmoothDivisor (m i) N R
  have hpoint (i : ι) (hi : i ∈ s) :
      ((m i).divisors.card : ℝ) ≤
        (2 : ℝ) ^ (2 * K) * smallCount (m i) N +
        (∑ r ∈ Ico 2 R, (2 : ℝ) ^ (K * (r + 1) + 1) * smoothCount (m i) N r) +
        (if E i then T else 0) := by
    by_cases he : E i
    · rw [if_pos he]
      exact (hbound i hi he).trans (le_add_of_nonneg_left (by positivity))
    · rw [if_neg he, add_zero]
      exact_mod_cast prime_prefix_majorant K N R (m i) hK hN hR (hm i hi) (hmK i hi) he
  have hsum := sum_le_sum hpoint
  have hex : (∑ i ∈ s, if E i then T else 0) = T * ((s.filter E).card : ℝ) := by
    rw [← sum_filter]
    simp [mul_comm]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_comm, hex] at hsum
  simp_rw [← mul_sum] at hsum
  apply hsum.trans
  apply add_le_add
  · apply add_le_add
    · exact mul_le_mul_of_nonneg_left (family_small_sum_le s m ρ N lam hm hcount) (by positivity)
    · apply sum_le_sum
      intro r hr
      exact mul_le_mul_of_nonneg_left (family_smooth_sum_le s m ρ N r lam hm hcount)
        (by positivity)
  · exact mul_le_mul_of_nonneg_left (family_exception_count_le s m ρ N R lam hm hcount) hT

end Erdos975.DivisorSieve
