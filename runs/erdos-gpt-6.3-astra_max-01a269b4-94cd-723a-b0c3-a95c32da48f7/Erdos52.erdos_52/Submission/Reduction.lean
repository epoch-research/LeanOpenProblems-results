import Mathlib

/-!
# A finite, positive-integer formulation of the sum–product estimate

We can discard bounded cardinalities, pass to only positive elements, and use
only natural powers in the growth condition.
-/

open scoped Pointwise

namespace Erdos52

/-- The larger of the two cardinalities in the question. -/
def growth (A : Finset ℤ) : ℕ := max (A + A).card (A * A).card

lemma growth_mono {A B : Finset ℤ} (h : B ⊆ A) : growth B ≤ growth A :=
  max_le_max (Finset.card_le_card (Finset.add_subset_add h h))
    (Finset.card_le_card (Finset.mul_subset_mul h h))

lemma card_le_growth (A : Finset ℤ) : A.card ≤ growth A := by
  rcases A.eq_empty_or_nonempty with rfl | h
  · exact Nat.zero_le _
  · exact (Finset.card_le_card_add_right h).trans (le_max_left _ _)

lemma growth_neg_le (A : Finset ℤ) : growth (-A) ≤ growth A := by
  have h₁ : -A + -A ⊆ -(A + A) := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_neg.mp hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_neg.mp hz
    exact Finset.mem_neg.mpr ⟨a + b, Finset.add_mem_add ha hb, neg_add _ _⟩
  have h₂ : -A * -A ⊆ A * A := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_mul.mp hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_neg.mp hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_neg.mp hz
    rw [neg_mul_neg]
    exact Finset.mul_mem_mul ha hb
  exact max_le_max ((Finset.card_le_card h₁).trans_eq (Finset.card_neg _))
    (Finset.card_le_card h₂)

/-- Choose the larger strict sign class, reversing signs if necessary. -/
lemma positive_part_bounds (A : Finset ℤ) : ∃ B : Finset ℤ,
    (∀ b ∈ B, 0 < b) ∧ growth B ≤ growth A ∧ A.card ≤ 2 * B.card + 1 ∧ B.card ≤ A.card := by
  let P := A.filter (0 < ·)
  let D := A.filter (· < 0)
  have h : A.card ≤ P.card + D.card + 1 := by
    have h' : A ⊆ (P ∪ D) ∪ {0} := by
      intro a ha
      rcases lt_trichotomy a 0 with h | rfl | h <;> simp [P, D, *]
    calc
      A.card ≤ _ := Finset.card_le_card h'
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add (Finset.card_union_le _ _) (by simp)
  rcases le_total D.card P.card with h' | h'
  · exact ⟨P, fun _ hb ↦ (Finset.mem_filter.mp hb).2,
      growth_mono (Finset.filter_subset _ _), by omega, Finset.card_filter_le _ _⟩
  · refine ⟨-D, ?_, (growth_neg_le D).trans (growth_mono (Finset.filter_subset _ _)),
      by rw [Finset.card_neg]; omega, by rw [Finset.card_neg]; exact Finset.card_filter_le _ _⟩
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_neg.mp hb
    exact neg_pos.mpr (Finset.mem_filter.mp ha).2

lemma positive_part (A : Finset ℤ) : ∃ B : Finset ℤ,
    (∀ b ∈ B, 0 < b) ∧ growth B ≤ growth A ∧ A.card ≤ 2 * B.card + 1 := by
  obtain ⟨B, hb, hba, hn, _⟩ := positive_part_bounds A
  exact ⟨B, hb, hba, hn⟩

/-- Only integer arithmetic and an eventual lower bound are needed here. -/
def LargeGrowth : Prop :=
  ∀ k : ℕ, 0 < k → ∃ n : ℕ, ∀ A : Finset ℤ,
    (∀ a ∈ A, 0 < a) → n ≤ A.card → A.card ^ (2 * k - 1) ≤ growth A ^ k

private lemma real_growth_of_power {k : ℕ} {ε : ℝ} (hk : 0 < k) (h : 1 < ε * k)
    (A : Finset ℤ) (hA : 0 < A.card) (hp : A.card ^ (2 * k - 1) ≤ growth A ^ k) :
    (A.card : ℝ) ^ (2 - ε) ≤ growth A := by
  apply le_of_pow_le_pow_left₀ hk.ne' (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity)]
  calc
    _ ≤ (A.card : ℝ) ^ ((↑(2 * k - 1 : ℕ)) : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hA)
      rw [Nat.cast_sub (by omega)]
      push_cast
      linarith
    _ ≤ _ := by rw [Real.rpow_natCast]; exact_mod_cast hp

/-- Reduction from signed sets and real powers to `LargeGrowth`. -/
theorem from_large_growth (h : LargeGrowth) : ∀ (ε : ℝ), 0 < ε → ε < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℤ,
    (max (A + A).card (A * A).card : ℝ) ≥ C * (A.card : ℝ) ^ (2 - ε) := by
  intro ε h₀ h₁
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkr : (0 : ℝ) < k := (by positivity : 0 < 1 / ε).trans hk
  have hk' : 0 < k := by exact_mod_cast hkr
  obtain ⟨n, hn⟩ := h k hk'
  let M := 2 * n + 3
  have hM : (0 : ℝ) < M := by dsimp [M]; positivity
  have he : 0 < 2 - ε := by linarith
  refine ⟨((M : ℝ) ^ (2 - ε))⁻¹, by positivity, ?_⟩
  intro A
  rw [ge_iff_le, ← Nat.cast_max]
  change _ ≤ (growth A : ℝ)
  rw [inv_mul_le_iff₀ (by positivity)]
  by_cases hA : A.card = 0
  · rw [hA, Nat.cast_zero, Real.zero_rpow he.ne']
    positivity
  obtain ⟨B, hB, hg, hs⟩ := positive_part A
  by_cases hB' : n + 1 ≤ B.card
  · have hpow := real_growth_of_power hk' (show 1 < ε * k by
      simpa only [mul_comm] using (div_lt_iff₀ h₀).mp hk) B (by omega)
      (hn B hB (by omega))
    calc
      _ ≤ ((M : ℝ) * B.card) ^ (2 - ε) := by
        apply Real.rpow_le_rpow (by positivity) _ he.le
        exact_mod_cast (show A.card ≤ M * B.card by dsimp [M]; nlinarith)
      _ = _ := Real.mul_rpow hM.le (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpow.trans (by exact_mod_cast hg)) (by positivity)
  · have hcard : A.card ≤ M := by dsimp [M]; omega
    have hone : 1 ≤ growth A := (show 1 ≤ A.card by omega).trans (card_le_growth A)
    exact (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hcard) he.le).trans
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hone))

/-- The unknown multiplicative constant can be absorbed into the difference
between two positive exponents. -/
theorem large_growth_of_bound (h : ∀ (ε : ℝ), 0 < ε → ε < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℤ,
    (max (A + A).card (A * A).card : ℝ) ≥ C * (A.card : ℝ) ^ (2 - ε)) :
    LargeGrowth := by
  intro k hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let ε : ℝ := 1 / (2 * k)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have he : ε < 1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * k)).2 (by linarith)
  obtain ⟨C, hC, hG⟩ := h ε hε he
  obtain ⟨n, hn⟩ := exists_nat_ge ((C ^ k)⁻¹ ^ 2)
  refine ⟨n + 1, ?_⟩
  intro A _ hA
  have hpos : (0 : ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
  have hpow : (C ^ k)⁻¹ ≤ (A.card : ℝ) ^ (1 / 2 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [← Real.rpow_mul_natCast hpos.le]
    rw [show (1 / 2 : ℝ) * (↑(2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    exact hn.trans (by exact_mod_cast (show n ≤ A.card by omega))
  have h1 : 1 ≤ (A.card : ℝ) ^ (1 / 2 : ℝ) * C ^ k :=
    (inv_le_iff_one_le_mul₀ (by positivity)).1 hpow
  have h2 : ((2 * k - 1 : ℕ) : ℝ) + 1 / 2 = (2 - ε) * k := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    dsimp [ε]
    field_simp
    ring
  have h3 := hG A
  rw [ge_iff_le, ← Nat.cast_max] at h3
  have ht : (A.card : ℝ) ^ (2 * k - 1 : ℕ) ≤ (growth A : ℝ) ^ k := by
    calc
      _ ≤ (A.card : ℝ) ^ (2 * k - 1 : ℕ) * (A.card ^ (1 / 2 : ℝ) * C ^ k) :=
        le_mul_of_one_le_right (by positivity) h1
      _ = (C * (A.card : ℝ) ^ (2 - ε)) ^ k := by
        rw [← mul_assoc, mul_pow, mul_comm (C ^ k), ← Real.rpow_mul_natCast hpos.le,
          ← h2, Real.rpow_add hpos, Real.rpow_natCast]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h3 k
  exact_mod_cast ht

end Erdos52
