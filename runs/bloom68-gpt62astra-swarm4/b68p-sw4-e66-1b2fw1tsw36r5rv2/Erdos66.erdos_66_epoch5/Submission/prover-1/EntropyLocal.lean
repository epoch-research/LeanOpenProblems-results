import FormalConjecturesUtil

/-! # Finite entropy bound for signature palette tables

Each index contributes two `R`-choices and `16 * K` entries with at most
`4 * L ^ 2 + 1` choices each. The power bound on `L` pays for the `log L`
part of the entropy; the remaining cost per entry is at most `log 5`.
-/

namespace Erdos66.Entropy

variable {ι : Type*}

/-- Total palette size, as a natural number (the empty product is one). -/
def Tables (s : Finset ι) (R L K : ι → ℕ) : ℕ :=
  ∏ i ∈ s, R i ^ 2 * (4 * L i ^ 2 + 1) ^ (16 * K i)

private theorem log_factor_le {p R L K h k : ℕ} (hk : 1 ≤ k) (hR : 0 < R) (hL : 0 < L)
    (hsize : L ^ (h ^ 2) ≤ p ^ 10) (hcap : k * K ≤ h ^ 2) :
    Real.log ((R ^ 2 * (4 * L ^ 2 + 1) ^ (16 * K) : ℕ) : ℝ) ≤
      2 * Real.log R + 16 * Real.log 5 * K + (320 / (k : ℝ)) * Real.log p := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hL₂ : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by exact_mod_cast Nat.succ_le_of_lt (pow_pos hL 2)
  have hpal : Real.log (4 * (L : ℝ) ^ 2 + 1) ≤ Real.log 5 + 2 * Real.log L := calc
    _ ≤ Real.log (5 * (L : ℝ) ^ 2) := Real.log_le_log (by positivity) (by linarith only [hL₂])
    _ = _ := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num
  have hbudget : (k : ℝ) * K * Real.log L ≤ 10 * Real.log p := calc
    _ ≤ (↑(h ^ 2) : ℝ) * Real.log L :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcap) (Real.log_natCast_nonneg L)
    _ = Real.log ((L : ℝ) ^ (h ^ 2)) := (Real.log_pow ..).symm
    _ ≤ Real.log ((p : ℝ) ^ 10) := Real.log_le_log (pow_pos hL' _) (by exact_mod_cast hsize)
    _ = _ := by norm_num [Real.log_pow]
  have hscaled : 32 * (K : ℝ) * Real.log L ≤ (320 / (k : ℝ)) * Real.log p := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hk']
    linear_combination 32 * hbudget
  calc
    _ = 2 * Real.log R + (16 * (K : ℝ)) * Real.log (4 * (L : ℝ) ^ 2 + 1) := by
      push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      norm_num
    _ ≤ 2 * Real.log R + (16 * (K : ℝ)) * (Real.log 5 + 2 * Real.log L) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hpal (by positivity))
    _ = 2 * Real.log R + 16 * Real.log 5 * K + 32 * K * Real.log L := by ring
    _ ≤ _ := add_le_add le_rfl hscaled

variable {s : Finset ι} {p R L K h : ι → ℕ} {k : ℕ}
variable (hk : 1 ≤ k) (hR : ∀ i ∈ s, 0 < R i) (hL : ∀ i ∈ s, 0 < L i)
    (hsize : ∀ i ∈ s, L i ^ (h i ^ 2) ≤ p i ^ 10) (hcap : ∀ i ∈ s, k * K i ≤ h i ^ 2)
include hk hR hL hsize hcap

/-- Finite entropy estimate. Only `R` and `L` need positivity hypotheses on `s`;
`K i` can be zero, and there is no nonemptiness assumption on `s`. -/
theorem log_Tables_le :
    Real.log (Tables s R L K : ℝ) ≤
      2 * (∑ i ∈ s, Real.log (R i)) + 16 * Real.log 5 * (∑ i ∈ s, (K i : ℝ)) +
        (320 / (k : ℝ)) * (∑ i ∈ s, Real.log (p i)) := by
  rw [Tables, Nat.cast_prod, Real.log_prod]
  · simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using
      (Finset.sum_le_sum fun i hi => log_factor_le hk (hR i hi) (hL i hi) (hsize i hi) (hcap i hi))
  · intro i hi
    have hRi := hR i hi
    positivity

/-- Uniform-cap form of `log_Tables_le`: replace the total `K` by `s.card * J`. -/
theorem log_Tables_le_card_mul {J : ℕ} (hK : ∀ i ∈ s, K i ≤ J) :
    Real.log (Tables s R L K : ℝ) ≤
      2 * (∑ i ∈ s, Real.log (R i)) + 16 * Real.log 5 * ((s.card : ℝ) * J) +
        (320 / (k : ℝ)) * (∑ i ∈ s, Real.log (p i)) := by
  have hsum : (∑ i ∈ s, (K i : ℝ)) ≤ (s.card : ℝ) * J := calc
    _ ≤ ∑ _i ∈ s, (J : ℝ) := Finset.sum_le_sum fun i hi => Nat.cast_le.mpr (hK i hi)
    _ = _ := by simp [nsmul_eq_mul]
  exact (log_Tables_le hk hR hL hsize hcap).trans
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (by positivity))) le_rfl)

end Erdos66.Entropy
