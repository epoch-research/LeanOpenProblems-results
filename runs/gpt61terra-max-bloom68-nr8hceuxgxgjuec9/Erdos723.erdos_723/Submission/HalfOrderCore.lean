import Submission.CrossArithmetic

/-!
A kernel-checked part of the half-order lifting argument.  The binary
minimum-distance premise is explicit; the file does not import the admitted
specification and proves no prime-power or nonexistence theorem.
-/

open Finset Matrix
open scoped BigOperators
namespace SparseCrossCode

set_option maxHeartbeats 0

/-- The number of odd integer coordinates is at most the squared norm. -/
theorem odd_support_le_energy {ι : Type} [Fintype ι] (y : ι → ℤ) :
    (((Finset.univ.filter fun i => ¬ (2 : ℤ) ∣ y i).card : ℕ) : ℤ) ≤
      ∑ i, (y i)^2 := by
  classical
  have hcard : (((Finset.univ.filter fun i => ¬ (2 : ℤ) ∣ y i).card : ℕ) : ℤ) =
      ∑ i, (if ¬ (2 : ℤ) ∣ y i then (1 : ℤ) else 0) := by
    symm
    simpa using (Finset.sum_boole (R := ℤ) (fun i : ι => ¬ (2 : ℤ) ∣ y i) Finset.univ)
  rw [hcard]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : (2 : ℤ) ∣ y i
  · simp [h, sq_nonneg]
  · simp only [h, not_false_eq_true, ↓reduceIte]
    have hn : y i ≠ 0 := by
      intro hz
      apply h
      simp [hz]
    have hs : y i ≤ -1 ∨ 1 ≤ y i := by omega
    rcases hs with hs | hs <;> nlinarith [sq_nonneg (y i - 1), sq_nonneg (y i + 1)]

/-- An energy below 14 and a binary-dual minimum of 14 force evenness. -/
theorem energy_small_forces_even {ι : Type} [Fintype ι] (y : ι → ℤ)
    (hmin : (Finset.univ.filter fun i => ¬ (2 : ℤ) ∣ y i).Nonempty →
      14 ≤ (Finset.univ.filter fun i => ¬ (2 : ℤ) ∣ y i).card)
    (hsmall : (∑ i, (y i)^2) < 14) :
    ∀ i, (2 : ℤ) ∣ y i := by
  classical
  intro i
  by_contra hi
  have hne : (Finset.univ.filter fun i => ¬ (2 : ℤ) ∣ y i).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hcard : (14 : ℤ) ≤ (((Finset.univ.filter fun i => ¬ (2 : ℤ) ∣ y i).card : ℕ) : ℤ) := by
    exact_mod_cast hmin hne
  have h := odd_support_le_energy y
  omega

/-- Arbitrary integral Gram factors: an order-12 mod-6 relation of energy
below 42 lifts to mod 12, provided the binary dual minimum is 14. -/
theorem gram12_small_relation_lifts {P L : Type} [Fintype P] [Fintype L] [DecidableEq L]
    (A : Matrix P L ℤ) (c : L → ℤ) (y : P → ℤ)
    (hg : Aᵀ * A = 12 • (1 : Matrix L L ℤ) + Matrix.of (fun _ _ => 1))
    (hc : ∑ l, c l = 0)
    (hAc : ∀ p, (A *ᵥ c) p = 6 * y p)
    (hmin : (Finset.univ.filter fun p => ¬ (2 : ℤ) ∣ y p).Nonempty →
      14 ≤ (Finset.univ.filter fun p => ¬ (2 : ℤ) ∣ y p).card)
    (hsmall : (∑ l, (c l)^2) < 42) :
    ∀ p, (12 : ℤ) ∣ (A *ᵥ c) p := by
  classical
  have hnorm := Erdos723CouplingArithmetic.matrix_norm_mulVec A 12 hg c
  rw [hc] at hnorm
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero] at hnorm
  have hleft : (∑ p, (A *ᵥ c) p ^ 2) = 36 * ∑ p, (y p)^2 := by
    simp_rw [hAc, mul_pow]
    norm_num
    rw [Finset.mul_sum]
  rw [hleft] at hnorm
  have hy : (∑ p, (y p)^2) < 14 := by nlinarith
  have heven := energy_small_forces_even y hmin hy
  intro p
  obtain ⟨z, hz⟩ := heven p
  rw [hAc p, hz]
  exact ⟨z, by ring⟩

/-- For signed coordinates the squared norm is the support cardinality. -/
theorem signed_energy_is_weight {ι : Type} [Fintype ι] (c : ι → ℤ)
    (hsign : ∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1) :
    (∑ i, (c i)^2) =
      (((Finset.univ.filter fun i => c i ≠ 0).card : ℕ) : ℤ) := by
  classical
  calc
    _ = ∑ i, (if c i ≠ 0 then (1 : ℤ) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases hsign i with h | h | h <;> simp [h]
    _ = _ := Finset.sum_boole (R := ℤ) (fun i => c i ≠ 0) Finset.univ

/-- In the signed case, the input energy is the ordinary Hamming weight. -/
theorem gram12_small_signed_relation_lifts {P L : Type}
    [Fintype P] [Fintype L] [DecidableEq L]
    (A : Matrix P L ℤ) (c : L → ℤ) (y : P → ℤ)
    (hg : Aᵀ * A = 12 • (1 : Matrix L L ℤ) + Matrix.of (fun _ _ => 1))
    (hc : ∑ l, c l = 0)
    (hsign : ∀ l, c l = -1 ∨ c l = 0 ∨ c l = 1)
    (hAc : ∀ p, (A *ᵥ c) p = 6 * y p)
    (hmin : (Finset.univ.filter fun p => ¬ (2 : ℤ) ∣ y p).Nonempty →
      14 ≤ (Finset.univ.filter fun p => ¬ (2 : ℤ) ∣ y p).card)
    (hsmall : (Finset.univ.filter fun l => c l ≠ 0).card < 42) :
    ∀ p, (12 : ℤ) ∣ (A *ᵥ c) p := by
  apply gram12_small_relation_lifts A c y hg hc hAc hmin
  rw [signed_energy_is_weight c hsign]
  exact_mod_cast hsmall

/-- The support of any residue reduction is bounded by the integer energy. -/
theorem residue_support_le_energy {ι : Type} [Fintype ι] (d : ℤ) (y : ι → ℤ) :
    (((Finset.univ.filter fun i => ¬ d ∣ y i).card : ℕ) : ℤ) ≤
      ∑ i, (y i)^2 := by
  classical
  have hcard : (((Finset.univ.filter fun i => ¬ d ∣ y i).card : ℕ) : ℤ) =
      ∑ i, (if ¬ d ∣ y i then (1 : ℤ) else 0) := by
    symm
    simpa using (Finset.sum_boole (R := ℤ) (fun i : ι => ¬ d ∣ y i) Finset.univ)
  rw [hcard]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : d ∣ y i
  · simp [h, sq_nonneg]
  · simp only [h, not_false_eq_true, ↓reduceIte]
    have hn : y i ≠ 0 := by
      intro hz
      apply h
      simp [hz]
    have hs : y i ≤ -1 ∨ 1 ≤ y i := by omega
    rcases hs with hs | hs <;> nlinarith [sq_nonneg (y i - 1), sq_nonneg (y i + 1)]

/-- Order 15: a balanced signed mod-5 relation below weight 40 lifts to
mod 15 when the ternary-dual minimum on the resulting residue is 24. -/
theorem gram15_small_signed_relation_lifts {P L : Type}
    [Fintype P] [Fintype L] [DecidableEq L]
    (A : Matrix P L ℤ) (c : L → ℤ) (y : P → ℤ)
    (hg : Aᵀ * A = 15 • (1 : Matrix L L ℤ) + Matrix.of (fun _ _ => 1))
    (hc : ∑ l, c l = 0)
    (hsign : ∀ l, c l = -1 ∨ c l = 0 ∨ c l = 1)
    (hAc : ∀ p, (A *ᵥ c) p = 5 * y p)
    (hmin : (Finset.univ.filter fun p => ¬ (3 : ℤ) ∣ y p).Nonempty →
      24 ≤ (Finset.univ.filter fun p => ¬ (3 : ℤ) ∣ y p).card)
    (hsmall : (Finset.univ.filter fun l => c l ≠ 0).card < 40) :
    ∀ p, (15 : ℤ) ∣ (A *ᵥ c) p := by
  classical
  have hnorm := Erdos723CouplingArithmetic.matrix_norm_mulVec A 15 hg c
  rw [hc] at hnorm
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero] at hnorm
  have hleft : (∑ p, (A *ᵥ c) p ^ 2) = 25 * ∑ p, (y p)^2 := by
    simp_rw [hAc, mul_pow]
    norm_num
    rw [Finset.mul_sum]
  rw [hleft] at hnorm
  have hcsmall : (∑ l, (c l)^2) < 40 := by
    rw [signed_energy_is_weight c hsign]
    exact_mod_cast hsmall
  have hy : (∑ p, (y p)^2) < 24 := by nlinarith
  have heven : ∀ p, (3 : ℤ) ∣ y p := by
    intro p
    by_contra hp
    have hne : (Finset.univ.filter fun p => ¬ (3 : ℤ) ∣ y p).Nonempty :=
      ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
    have hcard : (24 : ℤ) ≤ (((Finset.univ.filter fun p => ¬ (3 : ℤ) ∣ y p).card : ℕ) : ℤ) := by
      exact_mod_cast hmin hne
    have h := residue_support_le_energy 3 y
    omega
  intro p
  obtain ⟨z, hz⟩ := heven p
  rw [hAc p, hz]
  exact ⟨z, by ring⟩

end SparseCrossCode
